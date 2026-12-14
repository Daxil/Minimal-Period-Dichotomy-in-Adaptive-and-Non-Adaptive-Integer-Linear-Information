import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from period_checks import cube, least_block, maximal_lists, pair_table_width, widths


class PeriodChecks(unittest.TestCase):
    def test_terminal_pruning_with_repeats_and_zero_rows(self):
        points = cube(1, 1)
        rows = ((0,), (1,))
        family = ((), (0,), (0, 0), (0, 1), (1, 1))
        score = lambda point: point[0]
        self.assertEqual(widths(points, rows, family, score), (0, 0))
        self.assertEqual(widths(points, rows, maximal_lists(family), score), (0, 0))
        self.assertEqual(pair_table_width(points, rows, family, score), (0, 0))

    def test_residue_block_minimality(self):
        self.assertEqual(least_block([0, 2, 0, 2]), 2)
        self.assertEqual(least_block([0, 2, 1, 2]), 4)
        self.assertEqual(least_block([0, 0, 0]), 1)
