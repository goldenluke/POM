from __future__ import annotations

import unittest
from fractions import Fraction as F

from confirmation_statistics import (
    bootstrap_percentile_interval,
    exact_two_sided_sign_pvalue,
    outcome,
    paired_differences,
)


class ConfirmationStatisticsTests(unittest.TestCase):
    def test_paired_difference_and_bootstrap_are_seeded(self) -> None:
        differences = paired_differences([F(1), F(2)], [F(3), F(4)])
        self.assertEqual(differences, [F(-2), F(-2)])
        first = bootstrap_percentile_interval(differences, seed=9, replicates=100)
        second = bootstrap_percentile_interval(differences, seed=9, replicates=100)
        self.assertEqual(first, (F(-2), F(-2)))
        self.assertEqual(first, second)

    def test_exact_sign_test_and_outcomes(self) -> None:
        self.assertEqual(exact_two_sided_sign_pvalue([F(-1)] * 5), F(1, 16))
        self.assertEqual(outcome((F(-2), F(-1)), 30, 25), "positive")
        self.assertEqual(outcome((F(-1), F(1)), 30, 25), "null")
        self.assertEqual(outcome((F(1), F(2)), 30, 25), "unfavorable")
        self.assertEqual(outcome((F(-2), F(-1)), 24, 25), "inconclusive")


if __name__ == "__main__":
    unittest.main()
