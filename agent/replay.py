"""Fresh Lean replays of the recorded winning proofs under the original statements."""

import json
import os
import subprocess
import sys
from pathlib import Path

from tasks import source, TASKS


def verify(row):
    name, proof = row["task"], row["proof"]
    # Trusted saved benchmark output only. Never evaluate unknown Lean programs.
    if name in TASKS:
        text = source(name, proof)
    else:
        extra = json.loads(Path(__file__).with_name("extra.json").read_text())
        text = "import Std\n" + extra[name] + " := by\n  " + proof + "\n"
    text += "#print axioms target\n"
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=os.environ["TEST_PROJECT"],
        text=True,
        input=text,
        capture_output=True,
        check=True,
        timeout=90,
    )
    assert "sorryAx" not in result.stdout
    assert result.stdout == row["audit"], (result.stdout, row["audit"])


if __name__ == "__main__":
    checked = 0
    for path in sys.argv[1:]:
        with open(path) as f:
            for line in f:
                record = json.loads(line)
                for row in record.get("checks", [record]):
                    if row["success"]:
                        verify(row)
                        checked += 1
    print(checked, "successful Lean replays")
