from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.intervention import (
    certify_finite_catalog,
    compose_kernels,
    dual_screening_bound,
    garbling_monotonicity_certificate,
    lift_decoder,
    serializable_catalog,
)
from pom_audit.intervention_cli import intervention_payload


class GarblingTests(unittest.TestCase):
    def setUp(self) -> None:
        self.informative = [
            [F(1), F(0), F(0)],
            [F(0), F(1), F(0)],
            [F(0), F(0), F(1)],
        ]
        self.garbling = [
            [F(1, 2), F(1, 2), F(0)],
            [F(1, 2), F(0), F(1, 2)],
            [F(0), F(1, 2), F(1, 2)],
        ]
        self.coarsened = self.garbling
        self.targets = [F(0), F(0), F(1)]

    def test_composition_is_exact(self) -> None:
        self.assertEqual(
            compose_kernels(self.informative, self.garbling),
            self.coarsened,
        )

    def test_decoder_lift_is_conditional_mean(self) -> None:
        self.assertEqual(
            lift_decoder([F(0), F(2, 3), F(2, 3)], self.garbling),
            [F(1, 3), F(1, 3), F(2, 3)],
        )

    def test_more_informative_kernel_has_no_larger_risk(self) -> None:
        certificate = garbling_monotonicity_certificate(
            self.informative,
            self.coarsened,
            self.garbling,
            self.targets,
        )
        self.assertTrue(certificate["composition_exact"])
        self.assertEqual(certificate["informative_risk"], 0)
        self.assertEqual(certificate["coarsened_risk"], F(1, 3))
        self.assertEqual(certificate["improvement"], F(1, 3))
        self.assertEqual(certificate["lifted_upper"], F(1, 3))
        self.assertTrue(all(certificate["jensen_by_history"]))

    def test_wrong_garbling_is_rejected(self) -> None:
        wrong = [[F(1), F(0)], [F(1), F(0)], [F(1), F(0)]]
        with self.assertRaises(ValueError):
            garbling_monotonicity_certificate(
                self.informative,
                self.coarsened,
                wrong,
                self.targets,
            )


class CatalogTests(unittest.TestCase):
    def setUp(self) -> None:
        self.targets = [F(0), F(0), F(1)]
        self.candidates = [
            {
                "identifier": "single_state",
                "cost": F(1),
                "kernel": [[F(1)], [F(1)], [F(1)]],
            },
            {
                "identifier": "stochastic_cycle",
                "cost": F(3),
                "kernel": [
                    [F(1, 2), F(1, 2), F(0)],
                    [F(1, 2), F(0), F(1, 2)],
                    [F(0), F(1, 2), F(1, 2)],
                ],
            },
            {
                "identifier": "target_partition",
                "cost": F(2),
                "kernel": [
                    [F(1), F(0)],
                    [F(1), F(0)],
                    [F(0), F(1)],
                ],
            },
        ]

    def test_exact_catalog_optimum_respects_budget(self) -> None:
        result = certify_finite_catalog(
            self.candidates,
            self.targets,
            F(2),
            reference_prior=[F(1, 3)] * 3,
        )
        self.assertTrue(result["catalog_optimality_exact"])
        self.assertEqual(result["selected"], "target_partition")
        self.assertEqual(result["selected_risk"], 0)
        self.assertEqual(
            result["feasible_identifiers"],
            ["single_state", "target_partition"],
        )
        self.assertEqual(
            result["pareto_identifiers"],
            ["single_state", "target_partition"],
        )
        payload = serializable_catalog(result)
        self.assertEqual(payload["selected_risk"], "0")
        self.assertTrue(all(row["certificate"]["optimal"] for row in payload["audits"]))

    def test_budget_one_selects_single_state(self) -> None:
        result = certify_finite_catalog(self.candidates, self.targets, F(1))
        self.assertEqual(result["selected"], "single_state")
        self.assertEqual(result["selected_risk"], F(1, 2))

    def test_fixed_prior_is_only_a_lower_bound(self) -> None:
        cycle = self.candidates[1]["kernel"]
        bound = dual_screening_bound(cycle, self.targets, [F(1, 3)] * 3)
        self.assertEqual(bound, F(1, 3))

    def test_duplicate_identifier_is_rejected(self) -> None:
        duplicate = [dict(self.candidates[0]), dict(self.candidates[0])]
        with self.assertRaises(ValueError):
            certify_finite_catalog(duplicate, self.targets, F(2))

    def test_cli_payload_certifies_catalog_and_garbling(self) -> None:
        problem = {
            "targets": ["0", "0", "1"],
            "budget": "3",
            "candidates": [
                {
                    "identifier": "cycle",
                    "cost": "3",
                    "kernel": [
                        ["1/2", "1/2", "0"],
                        ["1/2", "0", "1/2"],
                        ["0", "1/2", "1/2"],
                    ],
                },
                {
                    "identifier": "identity",
                    "cost": "3",
                    "kernel": [
                        ["1", "0", "0"],
                        ["0", "1", "0"],
                        ["0", "0", "1"],
                    ],
                },
            ],
            "garbling_certificate": {
                "informative": "identity",
                "coarsened": "cycle",
                "garbling": [
                    ["1/2", "1/2", "0"],
                    ["1/2", "0", "1/2"],
                    ["0", "1/2", "1/2"],
                ],
            },
        }
        payload = intervention_payload(problem)
        self.assertEqual(payload["status"], "exact")
        self.assertEqual(payload["catalog"]["selected"], "identity")
        self.assertEqual(payload["garbling_certificate"]["improvement"], "1/3")


if __name__ == "__main__":
    unittest.main()
