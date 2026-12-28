"""Local Lean 4 workspace module graph and change/invalidation tracker."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import re

SKIP_DIRS = {".lake", ".git", ".beam", ".worktrees", "build", "__pycache__", "node_modules"}
CONFIG_FILES = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")

IMPORT_RE = re.compile(
    r"^\s*(?:(?P<vis>public|private)\s+)?"
    r"(?:(?P<meta>meta)\s+)?"
    r"import\s+"
    r"(?:(?P<all>all)\s+)?"
    r"(?P<mod>[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_'.]*)*)\b"
)
MODULE_HEADER_RE = re.compile(r"^\s*module\b")


@dataclass(frozen=True)
class ImportEdge:
    module: str
    is_public: bool
    is_meta: bool
    is_all: bool


@dataclass(frozen=True)
class ModuleInfo:
    module: str
    path: str  # POSIX relative path from workspace root
    is_module_file: bool
    imports: tuple[ImportEdge, ...]
    content_hash: str


def strip_lean_comments(text: str) -> str:
    """Remove Lean line comments (--) and nested block comments (/- ... -/), preserving strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def parse_header(text: str) -> tuple[bool, list[ImportEdge]]:
    """Extract `module` header flag and import edges from Lean source text."""
    clean = strip_lean_comments(text)
    is_module = False
    edges: list[ImportEdge] = []
    seen_non_header = False
    for raw in clean.splitlines():
        line = raw.strip()
        if not line:
            continue
        if not seen_non_header and not edges and MODULE_HEADER_RE.match(line):
            is_module = True
            continue
        if line == "prelude":
            continue
        m = IMPORT_RE.match(line)
        if m:
            vis = m.group("vis")
            # In legacy (non-module) Lean files, all imports are effectively public.
            # In Lean 4.38 `module` files, plain `import` is private unless marked `public`.
            is_public = (vis == "public") if is_module else (vis != "private")
            edges.append(
                ImportEdge(
                    module=m.group("mod"),
                    is_public=is_public,
                    is_meta=bool(m.group("meta")),
                    is_all=bool(m.group("all")),
                )
            )
            continue
        # Stop scanning once body commands begin (imports only appear in file header).
        if not line.startswith("#") and not line.startswith("set_option"):
            seen_non_header = True
            break
    return is_module, edges


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_src_dirs(root: Path) -> list[Path]:
    """Detect optional `srcDir` prefixes from lakefile.toml; always includes root."""
    dirs: list[Path] = []
    toml = root / "lakefile.toml"
    if toml.is_file():
        text = toml.read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r'^\s*srcDir\s*=\s*"([^"]+)"', text, flags=re.MULTILINE):
            cand = (root / m.group(1)).resolve()
            if cand.is_dir() and cand not in dirs:
                dirs.append(cand)
    if root not in dirs:
        dirs.append(root)
    return dirs


def path_to_module(root: Path, rel_path: str, src_dirs: list[Path]) -> str:
    abs_path = (root / rel_path).resolve()
    for base in src_dirs:
        try:
            sub = abs_path.relative_to(base)
            return ".".join(sub.with_suffix("").parts)
        except ValueError:
            continue
    return ".".join(Path(rel_path).with_suffix("").parts)


class WorkspaceGraph:
    """In-memory snapshot of a Lean workspace's local module import DAG."""

    def __init__(self, root: Path):
        self.root = Path(root).resolve(strict=True)
        self.config_hash: str = ""
        self.modules: dict[str, ModuleInfo] = {}  # module_name -> ModuleInfo
        self.by_path: dict[str, ModuleInfo] = {}  # rel_posix_path -> ModuleInfo
        self.deps: dict[str, list[str]] = {}  # rel_path -> local direct dep rel_paths
        self.consumers: dict[str, list[str]] = {}  # rel_path -> direct consumer rel_paths
        self.refresh()

    def _compute_config_hash(self) -> str:
        h = hashlib.sha256()
        for name in CONFIG_FILES:
            p = self.root / name
            h.update(name.encode())
            if p.is_file():
                raw = p.read_bytes()
                # Lake auto-creates an empty lake-manifest.json on first invocation;
                # treat an empty manifest identically to absent so bootstrapping doesn't drop warm workers.
                if name == "lake-manifest.json":
                    try:
                        import json as _json
                        m = _json.loads(raw.decode("utf-8", errors="replace"))
                        if isinstance(m, dict) and not m.get("packages"):
                            h.update(b":empty:")
                            continue
                    except ValueError:
                        pass
                h.update(b":1:")
                h.update(raw)
            else:
                h.update(b":empty:" if name == "lake-manifest.json" else b":0:")
        return h.hexdigest()

    def _iter_lean_files(self) -> list[str]:
        found: list[str] = []
        for path in sorted(self.root.rglob("*.lean")):
            rel = path.relative_to(self.root)
            if any(part in SKIP_DIRS or part.startswith(".") for part in rel.parts):
                continue
            if rel.name == "lakefile.lean":
                continue
            if path.is_file():
                found.append(rel.as_posix())
        return found

    def refresh(self) -> dict[str, object]:
        """Rescan disk and return changes since the previous snapshot."""
        prev_config = self.config_hash
        prev_hashes = {p: info.content_hash for p, info in self.by_path.items()}
        prev_consumers = {p: list(cs) for p, cs in self.consumers.items()}

        new_config = self._compute_config_hash()
        src_dirs = read_src_dirs(self.root)

        modules: dict[str, ModuleInfo] = {}
        by_path: dict[str, ModuleInfo] = {}
        for rel in self._iter_lean_files():
            raw = (self.root / rel).read_bytes()
            text = raw.decode("utf-8", errors="replace")
            mod_name = path_to_module(self.root, rel, src_dirs)
            is_mod, edges = parse_header(text)
            info = ModuleInfo(
                module=mod_name,
                path=rel,
                is_module_file=is_mod,
                imports=tuple(edges),
                content_hash=sha256_bytes(raw),
            )
            modules[mod_name] = info
            by_path[rel] = info

        deps: dict[str, list[str]] = {p: [] for p in by_path}
        consumers: dict[str, list[str]] = {p: [] for p in by_path}
        for rel, info in by_path.items():
            seen: set[str] = set()
            for edge in info.imports:
                target = modules.get(edge.module)
                if target and target.path != rel and target.path not in seen:
                    seen.add(target.path)
                    deps[rel].append(target.path)
                    consumers[target.path].append(rel)
        for d in (deps, consumers):
            for k in d:
                d[k].sort()

        new_hashes = {p: info.content_hash for p, info in by_path.items()}
        added = sorted(p for p in new_hashes if p not in prev_hashes)
        deleted = sorted(p for p in prev_hashes if p not in new_hashes)
        modified = sorted(p for p in new_hashes if p in prev_hashes and new_hashes[p] != prev_hashes[p])
        deleted_consumers = sorted(
            {
                c
                for d in deleted
                for c in prev_consumers.get(d, [])
                if c in new_hashes
            }
        )

        self.config_hash = new_config
        self.modules = modules
        self.by_path = by_path
        self.deps = deps
        self.consumers = consumers

        return {
            "config_changed": bool(prev_config and new_config != prev_config),
            "added": added,
            "modified": modified,
            "deleted": deleted,
            "deleted_consumers": deleted_consumers,
        }

    def normalize_path(self, file_path: str) -> str:
        p = Path(file_path)
        full = (p if p.is_absolute() else self.root / p).resolve(strict=False)
        rel = full.relative_to(self.root)
        return rel.as_posix()

    def local_deps_closure(self, paths: list[str]) -> list[str]:
        """All local modules transitively imported by `paths` (excluding `paths`), topologically sorted."""
        visited: set[str] = set()
        order: list[str] = []

        def dfs(p: str) -> None:
            if p in visited:
                return
            visited.add(p)
            for dep in self.deps.get(p, []):
                dfs(dep)
            order.append(p)

        for p in paths:
            for dep in self.deps.get(p, []):
                dfs(dep)
        target_set = set(paths)
        return [p for p in order if p not in target_set]

    def topo_order(self, paths: list[str]) -> tuple[list[str], list[list[str]]]:
        """Return (ordered_paths, cycles) over the induced subgraph of `paths`."""
        subset = set(paths)
        state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
        stack: list[str] = []
        order: list[str] = []
        cycles: list[list[str]] = []

        def dfs(u: str) -> None:
            state[u] = 1
            stack.append(u)
            for dep in self.deps.get(u, []):
                if dep not in subset:
                    continue
                st = state.get(dep, 0)
                if st == 0:
                    dfs(dep)
                elif st == 1:
                    idx = stack.index(dep)
                    cycles.append(stack[idx:] + [dep])
            stack.pop()
            state[u] = 2
            order.append(u)

        for p in sorted(subset):
            if state.get(p, 0) == 0:
                dfs(p)
        return order, cycles

    def direct_consumers(self, paths: list[str]) -> list[str]:
        seed = set(paths)
        out = sorted({c for p in seed for c in self.consumers.get(p, []) if c not in seed})
        ordered, _ = self.topo_order(out)
        return ordered

    def transitive_consumers(self, paths: list[str]) -> list[str]:
        seed = set(paths)
        seen: set[str] = set()
        queue = list(sorted(seed))
        while queue:
            cur = queue.pop(0)
            for c in self.consumers.get(cur, []):
                if c not in seed and c not in seen:
                    seen.add(c)
                    queue.append(c)
        ordered, _ = self.topo_order(list(seen))
        return ordered

    def stale_artifact_paths(self, rel_path: str) -> list[Path]:
        """Locate Lake build artifacts for a deleted local module inside root/.lake/build."""
        mod = ".".join(Path(rel_path).with_suffix("").parts)
        rel_mod = Path(*mod.split("."))
        build_lib = self.root / ".lake" / "build" / "lib" / "lean"
        candidates: list[Path] = []
        for ext in (
            ".olean",
            ".olean.server",
            ".olean.private",
            ".ilean",
            ".trace",
            ".hash",
            ".olean.hash",
            ".ilean.hash",
            ".olean.server.hash",
            ".olean.private.hash",
        ):
            p = build_lib / (str(rel_mod) + ext)
            if p.is_file():
                candidates.append(p)
        return candidates

    def has_olean(self, rel_path: str) -> bool:
        mod = self.by_path[rel_path].module if rel_path in self.by_path else ".".join(
            Path(rel_path).with_suffix("").parts
        )
        olean = self.root / ".lake" / "build" / "lib" / "lean" / Path(*mod.split(".")).with_suffix(".olean")
        return olean.is_file()
