from __future__ import annotations

import unittest
from fractions import Fraction as F

from analysis_core import (
    LongitudinalRecord,
    build_kernel,
    coverage_weighted_allocation,
    median_fraction,
    quantize_map,
    round_half_up,
    valid_allocations,
)


def record(subject: str, values: tuple[F | None, ...], target: F) -> LongitudinalRecord:
    return LongitudinalRecord(
        subjectid=subject,
        caseid=subject,
        minutes=values,
        target=target,
        coverage=F(sum(value is not None for value in values), len(values)),
    )


class QuantizationTests(unittest.TestCase):
    def test_exact_median(self) -> None:
        self.assertEqual(median_fraction([F(1), F(4), F(2)]), F(2))
        self.assertEqual(median_fraction([F(1), F(4)]), F(5, 2))

    def test_half_up(self) -> None:
        self.assertEqual(round_half_up(F(1, 2)), 1)
        self.assertEqual(round_half_up(F(3, 2)), 2)

    def test_reserved_missing_and_endpoints(self) -> None:
        self.assertEqual(quantize_map(None, 1), 0)
        self.assertEqual(quantize_map(F(20), 1), 1)
        self.assertEqual(quantize_map(F(160), 1), 1)
        self.assertEqual(quantize_map(None, 2), 0)
        self.assertEqual(quantize_map(F(20), 2), 1)
        self.assertEqual(quantize_map(F(160), 2), 3)
        self.assertEqual(quantize_map(F(200), 2), 3)


class KernelTests(unittest.TestCase):
    def test_candidate_space_is_finite_and_cost_matched(self) -> None:
        candidates = valid_allocations()
        self.assertEqual(len(candidates), 1107)
        self.assertTrue(all(sum(candidate) == 8 for candidate in candidates))

    def test_kernel_is_exactly_normalized(self) -> None:
        first = record("a", tuple([F(60)] * 240), F(0))
        second_values = tuple(
            F(20) if minute % 2 == 0 else F(160)
            for minute in range(240)
        )
        second = record("b", second_values, F(1))
        kernel, alphabet = build_kernel(
            [first, second],
            (2, 2, 1, 1, 1, 1, 0, 0),
        )
        self.assertGreaterEqual(len(alphabet), 2)
        self.assertTrue(all(sum(row, F(0)) == 1 for row in kernel))

    def test_coverage_baseline_has_valid_cost(self) -> None:
        values = tuple(
            F(80) if minute < 120 else None
            for minute in range(240)
        )
        allocation = coverage_weighted_allocation([record("a", values, F(0))])
        self.assertEqual(sum(allocation), 8)
        self.assertTrue(all(bits in (0, 1, 2) for bits in allocation))


if __name__ == "__main__":
    unittest.main()
