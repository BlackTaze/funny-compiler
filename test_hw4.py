import itertools
import json
import unittest
from pathlib import Path

from hw4 import compile_source
from optimize import PASSES
from runtime import run

EXAMPLES = Path(__file__).parent / "examples"


class CompilerTests(unittest.TestCase):
    def test_passes_loop_and_cfg(self):
        source = (EXAMPLES / "sum.fn").read_text()
        for count in range(4):
            for passes in itertools.combinations(PASSES, count):
                report = compile_source(source, passes)
                if not passes:
                    self.assertEqual(report["before"], report["after"])
                for stage in report.values():
                    for n in range(-2, 12):
                        expected = sum(2*i if i % 2 == 0 else 1 for i in range(n))
                        self.assertEqual(run(stage["functions"], "main", [n]), expected)
                    cfg = stage["analysis"]["main"]["cfg"]
                    self.assertTrue(any(len(edges) == 2 for edges in cfg.values()))
                    self.assertTrue(any(int(s[1:]) < int(b[1:]) for b in cfg for s in cfg[b]))
        self.assertEqual(report, json.loads((EXAMPLES / "sum.json").read_text()))

    def test_effects_traps_and_short_circuit(self):
        source = """
        function set(int[] a) returns bool r { a[0] = 5; r = true; }
        function main(int[] a, bool b) returns int r {
            bool unused = b && set(a);
            bool safe = true || 1 / 0 == 0;
            r = a[0];
        }"""
        for stage in compile_source(source).values():
            for flag in (True, False):
                arr = [7]
                expected = 5 if flag else 7
                self.assertEqual(run(stage["functions"], "main", [arr, flag]), expected)
                self.assertEqual(arr, [expected])
        for expr, error in [("1 / 0", ZeroDivisionError), ("a[-1]", IndexError)]:
            src = f"function f(int[] a) returns int r {{ int dead = {expr}; }}"
            for stage in compile_source(src).values():
                with self.assertRaises(error):
                    run(stage["functions"], "f", [[1]])

    def test_colors_and_integer_semantics(self):
        source = "function f(int x) returns int r { r = (x + 1) * (x - 1); }"
        for stage in compile_source(source).values():
            analysis = stage["analysis"]["f"]
            self.assertEqual(analysis["metrics"]["colors"], 2)
            for temp, neighbors in analysis["conflicts"].items():
                for neighbor in neighbors:
                    self.assertNotEqual(analysis["colors"][temp], analysis["colors"][neighbor])
        src = "function f() returns int r { r = 2147483647 + 1 + (-7 % 3); }"
        for stage in compile_source(src).values():
            self.assertEqual(run(stage["functions"], "f", []), 2147483647)

    def test_frontend_error(self):
        with self.assertRaisesRegex(ValueError, "unknown variable"):
            compile_source("function f() returns int r { r = missing; }")


if __name__ == "__main__":
    unittest.main()
