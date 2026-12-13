from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.screening import (
    exact_obstruction_profile,
    intervention_budget_certificate,
    prior_bank_screen,
    threshold_order_from_profile,
    threshold_witness,
    verify_preserved_output_intervention,
)


class DiagnosticProfileTests(unittest.TestCase):
    def setUp(self) -> None:
        self.targets = [F(0), F(0), F(1)]
        self.kernel_a = [
            [F(2, 3), F(1, 3), F(0)],
            [F(0), F(1), F(0)],
            [F(2, 3), F(0), F(1, 3)],
        ]
        self.kernel_b = [
            [F(1, 2), F(1, 2), F(0)],
            [F(1, 2), F(0), F(1, 2)],
            [F(0), F(1, 2), F(1, 2)],
        ]

    def test_equal_global_risk_different_profiles(self) -> None:
        profile_a = exact_obstruction_profile(self.kernel_a, self.targets)
        profile_b = exact_obstruction_profile(self.kernel_b, self.targets)
        self.assertEqual(profile_a["global_risk"], F(1, 3))
        self.assertEqual(profile_b["global_risk"], F(1, 3))
        self.assertEqual([row["risk"] for row in profile_a["rows"]], [0, F(1, 3), F(1, 3)])
        self.assertEqual([row["risk"] for row in profile_b["rows"]], [0, F(1, 4), F(1, 3)])
        self.assertEqual(profile_a["critical_order"], 2)
        self.assertEqual(profile_b["critical_order"], 3)

    def test_threshold_order_distinguishes_the_kernels(self) -> None:
        profile_a = exact_obstruction_profile(self.kernel_a, self.targets)
        profile_b = exact_obstruction_profile(self.kernel_b, self.targets)
        self.assertEqual(threshold_order_from_profile(profile_a, F(1, 3)), 2)
        self.assertEqual(threshold_order_from_profile(profile_b, F(1, 3)), 3)
        self.assertIsNone(threshold_order_from_profile(profile_b, F(2, 5)))

    def test_early_threshold_witness_does_not_solve_full_family_for_a(self) -> None:
        result = threshold_witness(self.kernel_a, self.targets, F(1, 3))
        self.assertTrue(result["eliminated"])
        self.assertEqual(result["threshold_order"], 2)
        self.assertEqual(result["witness"], (0, 2))
        self.assertLess(result["solver_calls"], 7)

    def test_order_two_does_not_eliminate_collective_kernel(self) -> None:
        result = threshold_witness(
            self.kernel_b,
            self.targets,
            F(1, 3),
            max_order=2,
        )
        self.assertFalse(result["eliminated"])
        self.assertEqual(result["solver_calls"], 6)


class PriorAndInterventionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.kernel = [
            [F(1, 2), F(1, 2), F(0)],
            [F(1, 2), F(0), F(1, 2)],
            [F(0), F(1, 2), F(1, 2)],
        ]
        self.targets = [F(0), F(0), F(1)]
        self.decoder = [F(0), F(2, 3), F(2, 3)]
        self.prior = [F(1, 3), F(1, 3), F(1, 3)]

    def test_equal_bound_discards_a_tie_only_for_strict_improvement(self) -> None:
        result = prior_bank_screen(
            self.kernel,
            self.targets,
            [self.prior],
            F(1, 3),
        )
        self.assertTrue(result["eliminated"])
        self.assertEqual(result["lower_bound"], F(1, 3))
        self.assertEqual(result["lower_bound"], result["incumbent_upper"])

    def test_column_contributions_bound_intervention(self) -> None:
        result = intervention_budget_certificate(
            self.kernel,
            self.targets,
            self.decoder,
            self.prior,
            [1],
            F(0),
        )
        self.assertEqual(result["column_contributions"], [F(0), F(1, 6), F(1, 6)])
        self.assertEqual(result["post_intervention_lower_bound"], F(1, 6))
        self.assertFalse(result["necessary_condition_satisfied"])

    def test_preserved_columns_are_checked_on_a_refinement(self) -> None:
        modified = [
            [F(1, 2), F(0), F(1, 4), F(1, 4)],
            [F(1, 2), F(1, 2), F(0), F(0)],
            [F(0), F(1, 2), F(0), F(1, 2)],
        ]
        result = verify_preserved_output_intervention(
            self.kernel,
            modified,
            self.targets,
            self.decoder,
            self.prior,
            [1],
            {0: 0, 2: 1},
        )
        self.assertTrue(result["bound_verified"])
        self.assertEqual(result["coarse_lower_bound"], F(1, 6))
        self.assertGreaterEqual(
            result["modified_dual_lower_bound"],
            result["coarse_lower_bound"],
        )

    def test_false_preservation_claim_is_rejected(self) -> None:
        modified = [row[:] for row in self.kernel]
        modified[0][0] = F(1, 3)
        modified[0][1] = F(2, 3)
        with self.assertRaises(ValueError):
            verify_preserved_output_intervention(
                self.kernel,
                modified,
                self.targets,
                self.decoder,
                self.prior,
                [1],
                {0: 0, 2: 2},
            )


if __name__ == "__main__":
    unittest.main()
