import os
from pathlib import Path
import subprocess
import unittest
from compact import Beam, probe, dispatch
from tasks import TASKS, source


class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.b = Beam(os.environ["BEAM_SERVER"], os.environ["TEST_PROJECT"])
        cls.file = "CompactTest.lean"
        cls.path = cls.b.root / cls.file
        if cls.path.exists():
            cls.b.close()
            raise FileExistsError(cls.path)

    @classmethod
    def tearDownClass(cls):
        cls.b.close()
        cls.path.unlink(missing_ok=True)

    def test_proofs(self):
        for name, (_, proof) in TASKS.items():
            with self.subTest(name=name):
                src = source(name)
                self.path.write_text(src)
                args = self.b, self.file, len(src.splitlines()) - 1, 2
                self.assertTrue(probe(*args)[0]["target"])
                n = self.b.sequence
                self.assertEqual(probe(*args, ["skip", "rfl", proof]), {"solved": 2})
                self.assertEqual(self.b.sequence - n, 3)  # update, batch, replay
                self.assertEqual(probe(*args, ["(", proof]), {"solved": 1})
                self.assertIn("feedback", probe(*args, ["skip", "rfl"]))
                self.assertEqual(self.path.read_text(), src)
                r = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=self.b.root,
                    input=source(name, proof) + "#print axioms target\n", text=True,
                    capture_output=True)
                self.assertEqual(r.returncode, 0, r.stdout)
                self.assertNotIn("sorryAx", r.stdout)

    def test_input(self):
        with self.assertRaises(ValueError):
            probe(self.b, "bad.lean", -1, 2)
        self.assertEqual(len(dispatch(self.b, "tools/list", {})["tools"]), 1)

if __name__ == "__main__":
    unittest.main()
