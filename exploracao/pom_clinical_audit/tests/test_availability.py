from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.data import Measurement, PatientRecord
from pom_audit.empirical_availability import (
    AvailabilityRecord,
    build_kernel_from_masks,
    condition_nonempty,
    empirical_mask_distribution,
    independent_mask_distribution,
    mask_total_variation,
)
from pom_audit.exploratory_codecs import CodecSpec


def record(identifier: str, offset: int = 0) -> PatientRecord:
    return PatientRecord(
        "synthetic",
        identifier,
        identifier,
        None,
        tuple(
            Measurement(packet * 21600 + 60, packet, F(60 + offset + packet))
            for packet in range(4)
        ),
        "synthetic",
    )


class EmpiricalAvailabilityTests(unittest.TestCase):
    def test_packet_mask_uses_packet_end_plus_grace(self) -> None:
        timed = AvailabilityRecord(record("a"), (1000, 30000, 50000, 90000), (60, 120))
        self.assertEqual(timed.mask(0), 0b0111)
        self.assertEqual(timed.mask(60), 0b1111)

    def test_empirical_product_and_conditioned_channels_normalize_exactly(self) -> None:
        timed = (
            AvailabilityRecord(record("a"), (1, 1, 100000, 100000), ()),
            AvailabilityRecord(record("b"), (100000, 100000, 1, 1), ()),
        )
        empirical = empirical_mask_distribution(timed, 0)
        self.assertEqual(empirical, {3: F(1, 2), 12: F(1, 2)})
        product = independent_mask_distribution(empirical)
        self.assertEqual(sum(product.values(), F(0)), 1)
        self.assertGreater(mask_total_variation(empirical, product), 0)
        self.assertEqual(sum(condition_nonempty(empirical).values(), F(0)), 1)

    def test_kernel_from_empirical_masks_is_exactly_normalized(self) -> None:
        spec = CodecSpec(("mean",), 10, "omit", 6, "ordered")
        masks = {7: F(1, 3), 15: F(2, 3)}
        kernel, alphabet = build_kernel_from_masks((record("a"), record("b", 10)), spec, masks)
        self.assertTrue(alphabet)
        self.assertTrue(all(sum(row, F(0)) == 1 for row in kernel))


if __name__ == "__main__":
    unittest.main()
