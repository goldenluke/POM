from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.general_kernel import (
    critical_witness_by_enumeration,
    dual_bayes_certificate,
    helly_witness_bound,
    support_witness_from_certificate,
    verify_minimax_certificate,
    verify_solver_result,
    weighted_median_interval,
    weighted_median_solution,
)
from pom_audit.cli import certificate_payload
from pom_audit.minimax import solve_kernel


class WeightedMedianTests(unittest.TestCase):
    def test_interval_between_two_balanced_atoms(self) -> None:
        self.assertEqual(
            weighted_median_interval([F(0), F(2)], [F(1), F(1)]),
            (F(0), F(2)),
        )
        solution = weighted_median_solution([F(0), F(2)], [F(1), F(1)])
        self.assertEqual(solution["median"], F(1))
        self.assertEqual(solution["value"], F(2))
        self.assertEqual(sum(solution["signed"], F(0)), 0)

    def test_zero_mass_column_has_zero_value(self) -> None:
        solution = weighted_median_solution([F(-1), F(3)], [F(0), F(0)])
        self.assertEqual(solution["interval"], (F(-1), F(3)))
        self.assertEqual(solution["value"], 0)
        self.assertEqual(solution["signed"], [F(0), F(0)])


class GeneralKernelDualityTests(unittest.TestCase):
    def setUp(self) -> None:
        self.kernel = [
            [F(1), F(0)],
            [F(0), F(1)],
            [F(1, 2), F(1, 2)],
        ]
        self.targets = [F(0), F(0), F(1)]
        self.decoder = [F(1, 2), F(1, 2)]
        self.prior = [F(1, 4), F(1, 4), F(1, 2)]

    def test_columnwise_dual_is_exact(self) -> None:
        dual = dual_bayes_certificate(self.kernel, self.targets, self.prior)
        self.assertEqual(dual["value"], F(1, 2))
        self.assertEqual(dual["support"], [0, 1, 2])
        self.assertTrue(all(sum(column, F(0)) == 0 for column in zip(*dual["signed"])))

    def test_primal_dual_pair_certifies_collective_risk(self) -> None:
        certificate = verify_minimax_certificate(
            self.kernel,
            self.targets,
            self.decoder,
            self.prior,
        )
        self.assertTrue(certificate["optimal"])
        self.assertEqual(certificate["lower"], F(1, 2))
        self.assertEqual(certificate["upper"], F(1, 2))
        self.assertTrue(certificate["complementary_slackness"])
        self.assertTrue(certificate["decoder_is_bayes_for_prior"])

    def test_dual_support_is_a_witness(self) -> None:
        witness = support_witness_from_certificate(
            self.kernel,
            self.targets,
            self.decoder,
            self.prior,
        )
        self.assertEqual(witness["indices"], [0, 1, 2])
        self.assertEqual(witness["risk"], F(1, 2))

    def test_critical_order_equals_three(self) -> None:
        result = critical_witness_by_enumeration(self.kernel, self.targets)
        self.assertEqual(result["critical_order"], 3)
        self.assertEqual(result["witness"], (0, 1, 2))
        self.assertEqual(result["risk"], F(1, 2))
        self.assertEqual(result["helly_bound"], 3)

    def test_solver_output_is_independently_rechecked(self) -> None:
        result = solve_kernel(self.kernel, self.targets)
        certificate = verify_solver_result(self.kernel, self.targets, result)
        self.assertTrue(certificate["optimal"])
        self.assertEqual(certificate["lower"], F(1, 2))

    def test_nonoptimal_pair_keeps_positive_gap(self) -> None:
        certificate = verify_minimax_certificate(
            self.kernel,
            self.targets,
            [F(0), F(0)],
            [F(1, 3), F(1, 3), F(1, 3)],
        )
        self.assertFalse(certificate["optimal"])
        self.assertGreater(certificate["gap"], 0)

    def test_helly_bound(self) -> None:
        self.assertEqual(helly_witness_bound(20, 2), 3)
        self.assertEqual(helly_witness_bound(2, 20), 2)


class HeterogeneousScaleTests(unittest.TestCase):
    def test_common_private_formula_handles_unequal_scales(self) -> None:
        q = F(1, 5)
        kernel = [
            [q, 1 - q, F(0)],
            [q, F(0), 1 - q],
        ]
        targets = [F(0), F(3)]
        scales = [F(1), F(2)]
        result = solve_kernel(kernel, targets, scales)
        self.assertEqual(result["method"], "common_atom_private_support_formula")
        self.assertEqual(result["lower"], q)
        self.assertEqual(result["upper"], q)
        certificate = verify_solver_result(kernel, targets, result, scales)
        self.assertTrue(certificate["optimal"])
        self.assertEqual(certificate["lower"], q)
        self.assertEqual(result["prior"], [F(1, 3), F(2, 3)])


class NonStarKernelTests(unittest.TestCase):
    def test_stochastic_cycle_has_collective_order_three(self) -> None:
        kernel = [
            [F(1, 2), F(1, 2), F(0)],
            [F(1, 2), F(0), F(1, 2)],
            [F(0), F(1, 2), F(1, 2)],
        ]
        targets = [F(0), F(0), F(1)]
        result = solve_kernel(kernel, targets)
        certificate = verify_solver_result(kernel, targets, result)
        self.assertTrue(certificate["optimal"])
        self.assertEqual(certificate["lower"], F(1, 3))
        pair_risks = [
            solve_kernel(
                [kernel[left], kernel[right]],
                [targets[left], targets[right]],
            )["lower"]
            for left in range(3)
            for right in range(left + 1, 3)
        ]
        self.assertEqual(max(pair_risks), F(1, 4))
        critical = critical_witness_by_enumeration(kernel, targets)
        self.assertEqual(critical["critical_order"], 3)

    def test_one_optimal_support_need_not_be_cardinality_minimal(self) -> None:
        kernel = [[F(1)], [F(1)], [F(1)]]
        targets = [F(0), F(0), F(1)]
        certificate = verify_minimax_certificate(
            kernel,
            targets,
            [F(1, 2)],
            [F(1, 4), F(1, 4), F(1, 2)],
        )
        self.assertTrue(certificate["optimal"])
        self.assertEqual(len(certificate["prior_support"]), 3)
        critical = critical_witness_by_enumeration(kernel, targets)
        self.assertEqual(critical["critical_order"], 2)
        self.assertLess(critical["critical_order"], len(certificate["prior_support"]))

    def test_cli_payload_contains_reverified_exact_certificate(self) -> None:
        payload = certificate_payload(
            {
                "kernel": [["1/2", "1/2", "0"], ["1/2", "0", "1/2"], ["0", "1/2", "1/2"]],
                "targets": ["0", "0", "1"],
                "scales": ["1", "1", "1"],
            },
            include_profile=True,
        )
        self.assertEqual(payload["status"], "exact")
        self.assertEqual(payload["certificate"]["lower"], "1/3")
        self.assertEqual(payload["certificate"]["gap"], "0")
        self.assertEqual(payload["critical_witness"]["order"], 3)
        self.assertTrue(payload["support_witness"]["cardinality_minimal"])

    def test_near_target_numerical_vertex_is_repaired_exactly(self) -> None:
        kernel = [
            [F(0), F(0), F(1, 30), F(0), F(0), F(29, 30)],
            [F(0), F(0), F(0), F(0), F(1, 6), F(5, 6)],
            [F(4, 15), F(0), F(0), F(1, 30), F(8, 15), F(1, 6)],
            [F(0), F(1, 30), F(0), F(0), F(0), F(29, 30)],
            [F(0), F(0), F(0), F(0), F(0), F(1)],
            [F(0), F(0), F(0), F(0), F(0), F(1)],
            [F(0), F(0), F(1, 30), F(0), F(0), F(29, 30)],
            [F(0), F(0), F(0), F(0), F(0), F(1)],
        ]
        targets = [
            F(3, 239), F(17, 48), F(221, 239), F(31, 240),
            F(1, 10), F(7, 120), F(5, 239), F(1, 80),
        ]
        scales = [F(1, 20)] * len(targets)
        result = solve_kernel(kernel, targets, scales)
        certificate = verify_solver_result(kernel, targets, result, scales)
        self.assertTrue(certificate["optimal"])
        self.assertEqual(certificate["gap"], 0)
        self.assertEqual(certificate["lower"], F(2353055, 605148))

    def test_active_repair_uses_exact_bayes_value_of_rational_prior(self) -> None:
        kernel = [
            [F(0), F(0), F(1), F(0), F(0)],
            [F(0), F(13, 30), F(1, 2), F(1, 30), F(1, 30)],
            [F(0), F(0), F(1), F(0), F(0)],
            [F(0), F(0), F(29, 30), F(1, 30), F(0)],
            [F(0), F(0), F(1), F(0), F(0)],
            [F(0), F(0), F(1), F(0), F(0)],
            [F(4, 15), F(11, 30), F(11, 30), F(0), F(0)],
            [F(0), F(0), F(1), F(0), F(0)],
        ]
        targets = [
            F(1, 40), F(23, 60), F(0), F(0),
            F(7, 120), F(0), F(31, 40), F(1, 12),
        ]
        scales = [F(1, 20)] * len(targets)
        result = solve_kernel(kernel, targets, scales)
        certificate = verify_solver_result(kernel, targets, result, scales)
        self.assertTrue(result["optimal"])
        self.assertTrue(certificate["optimal"])
        self.assertEqual(result["gap"], 0)
        self.assertEqual(certificate["lower"], F(407429, 90360))


if __name__ == "__main__":
    unittest.main()
