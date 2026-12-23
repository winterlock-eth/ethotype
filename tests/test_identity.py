"""Regression checks for the offline property ID boundary."""
import subprocess
import sys
import unittest

from ethotype import identity


class Identity(unittest.TestCase):
    def test_isolated_imports(self):
        # A fresh interpreter avoids inheriting the test runner's network imports.
        script = r"""
import sys
sys.path.insert(0, sys.argv[1])
from ethotype import identity, inputs, models
identity.check_installation()
print(identity.property_id(b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"))
loaded = {m for m in sys.modules if m.startswith("ethotype.")}
assert loaded == {"ethotype.identity", "ethotype.models",
                  "ethotype.inputs", "ethotype.content"}, loaded
assert not {"cli", "socket", "urllib.request", "subprocess"}.intersection(sys.modules)
"""
        result = subprocess.check_output(
            [sys.executable, "-ISB", "-c", script, identity.ROOT.parent], text=True)
        self.assertEqual(result.strip(), "bafyreifmyqfk4cquo7gqnnu2ra3npnutxtheqsesujb6emsltnamim2u6q")

    def test_arguments_change_identity(self):
        body = b"\nc Demo.Code\nc Nat\nc True\nl 1 2\nl 0 3\n"
        self.assertNotEqual(identity.property_id(b"predicate-v1 wallet:owner" + body),
                            identity.property_id(b"predicate-v1 storage:0" + body))
        with self.assertRaises(ValueError):
            identity.property_id(b"predicate-v1 storage:00" + body)
