from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.data import Measurement, PatientRecord
from pom_audit.minimax import (
    common_private_support_solution,
    deterministic_risk,
    full_profile,
    risk_block,
    solve_kernel,
)
from pom_audit.representations import (
    Channel,
    conventional_config,
    observable_distribution,
    quantize_mm_hg,
    representation_library,
)


def record(identifier: str, values: tuple[int, ...]) -> PatientRecord:
    if len(values) != 8:
        raise ValueError("fixture usa duas observações por intervalo")
    measurements = []
    for index, value in enumerate(values):
        interval = index // 2
        measurements.append(Measurement(interval * 6 * 3600 + (index % 2) * 60, index, F(value)))
    return PatientRecord(
        source="synthetic",
        patient_id=identifier,
        stay_id=identifier,
        hospital_id="site",
        measurements=tuple(measurements),
        availability_contract="synthetic",
    )


class RepresentationTests(unittest.TestCase):
    def test_library_has_exactly_46_distinct_layouts(self) -> None:
        library = representation_library()
        self.assertEqual(len(library), 46)
        self.assertEqual(len({config.pairs for config in library}), 46)
        self.assertTrue(all(config.nominal_payload_bits == 100 for config in library))

    def test_quantization_uses_half_up_and_reserved_code(self) -> None:
        self.assertEqual(quantize_mm_hg(F(149, 2)), 75)
        self.assertEqual(quantize_mm_hg(F(148, 2)), 74)
        self.assertEqual(quantize_mm_hg(F(1000)), 254)

    def test_c1_is_exact_rational_distribution(self) -> None:
        sample = record("a", (60, 70, 61, 71, 62, 72, 63, 73))
        distribution = observable_distribution(sample, conventional_config(), Channel.c1())
        self.assertEqual(len(distribution), 16)
        self.assertEqual(sum(distribution.values(), F(0)), 1)
        empty = next(value for state, value in distribution.items() if state[0] == 0)
        self.assertEqual(empty, F(1, 256))

    def test_nonempty_channel_removes_only_empty_mask_and_renormalizes(self) -> None:
        sample = record("a", (60, 70, 61, 71, 62, 72, 63, 73))
        distribution = observable_distribution(sample, conventional_config(), Channel.nonempty_c1())
        self.assertEqual(len(distribution), 15)
        self.assertNotIn(0, {state[0] for state in distribution})
        self.assertEqual(sum(distribution.values(), F(0)), 1)


class MinimaxTests(unittest.TestCase):
    def test_rejects_invalid_kernel(self) -> None:
        with self.assertRaises(ValueError):
            solve_kernel([[F(1, 2)]], [F(0)])

    def test_common_atom_private_support_formula(self) -> None:
        q = F(1, 8)
        kernel = [
            [q, 1 - q, 0, 0],
            [q, 0, 1 - q, 0],
            [q, 0, 0, 1 - q],
        ]
        targets = [F(0), F(1, 4), F(1)]
        result = solve_kernel(kernel, targets)
        self.assertEqual(result["lower"], F(1, 16))
        self.assertEqual(result["upper"], F(1, 16))
        self.assertEqual(result["method"], "common_atom_private_support_formula")

    def test_formula_rejects_partially_shared_support(self) -> None:
        kernel = [
            [F(1, 2), F(1, 2), 0],
            [F(1, 2), F(1, 2), 0],
            [F(1, 2), 0, F(1, 2)],
        ]
        self.assertIsNone(common_private_support_solution(kernel, [F(0), F(1, 2), F(1)]))

    def test_deterministic_collisions_are_pairwise(self) -> None:
        result = deterministic_risk([(1,), (1,), (2,)], [F(0), F(1), F(1, 3)])
        self.assertEqual(result["lower"], F(1, 2))
        self.assertEqual(result["witness"], (0, 1))

    def test_realistic_channel_without_partial_collisions_has_order_two(self) -> None:
        records = (
            record("a", (60, 70, 61, 71, 62, 72, 63, 73)),
            record("b", (80, 81, 82, 83, 84, 85, 86, 87)),
            record("c", (55, 56, 57, 58, 59, 60, 61, 62)),
        )
        evaluation = risk_block(records, conventional_config(), Channel.c1())
        profile = full_profile(evaluation)
        self.assertEqual(profile["critical_order"], 2)
        self.assertEqual(evaluation["raw"]["method"], "common_atom_private_support_formula")


if __name__ == "__main__":
    unittest.main()
