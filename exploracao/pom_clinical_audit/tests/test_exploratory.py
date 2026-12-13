from __future__ import annotations

import unittest
from fractions import Fraction as F

from pom_audit.data import Measurement, PatientRecord
from pom_audit.exploratory_codecs import (
    CodecSpec,
    FlexibleChannel,
    baseline_codec,
    build_kernel,
    codec_grid,
    geometry_metrics,
    is_empty_state,
    observable_distribution,
    received_packet_count,
)


def fixture(identifier: str, offset: int = 0) -> PatientRecord:
    values = []
    for interval in range(4):
        values.extend(
            [
                Measurement(interval * 21600 + 60, 2 * interval, F(60 + offset + interval)),
                Measurement(interval * 21600 + 120, 2 * interval + 1, F(70 + offset + interval)),
            ]
        )
    return PatientRecord("synthetic", identifier, identifier, None, tuple(values), "synthetic")


class ExploratoryCodecTests(unittest.TestCase):
    def test_grid_and_baseline_cost(self) -> None:
        self.assertEqual(len(codec_grid()), 300)
        self.assertEqual(baseline_codec().nominal_payload_bits, 100)

    def test_ordered_state_exposes_true_mask(self) -> None:
        spec = CodecSpec(("mean",), 10, "omit", 6, "ordered")
        distribution = observable_distribution(fixture("a"), spec, FlexibleChannel.independent())
        empty = next(state for state in distribution if is_empty_state(state))
        self.assertEqual(empty[0], 0)
        self.assertEqual(distribution[empty], F(1, 256))
        for state in distribution:
            self.assertEqual(received_packet_count(state, spec), state[0].bit_count())

    def test_geometry_is_stratified_by_received_count(self) -> None:
        spec = CodecSpec(("mean",), 10, "omit", 6, "ordered")
        # Os deslocamentos atravessam limiares distintos de quantização entre
        # pacotes, criando classes compartilhadas próprias para máscaras com
        # um, dois e três pacotes recebidos.
        records = tuple(fixture(str(index), index) for index in range(8))
        metrics = geometry_metrics(records, spec)
        total = sum(float(metrics[f"partial_mass_received_{count}"]) for count in range(1, 5))
        self.assertAlmostEqual(total, float(metrics["partial_mass_mean"]))
        self.assertGreater(float(metrics["partial_mass_received_1"]), 0)
        self.assertGreater(float(metrics["partial_mass_received_2"]), 0)
        self.assertGreater(float(metrics["partial_mass_received_3"]), 0)

    def test_kernel_rows_are_exactly_normalized(self) -> None:
        spec = CodecSpec(("mean",), 10, "omit", 6, "ordered")
        kernel, _ = build_kernel(tuple(fixture(str(index), index) for index in range(4)), spec, FlexibleChannel.independent())
        self.assertTrue(all(sum(row, F(0)) == 1 for row in kernel))


if __name__ == "__main__":
    unittest.main()
