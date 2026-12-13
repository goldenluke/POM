from __future__ import annotations

import csv
import gzip
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

from analysis_core import LongitudinalRecord
from data_pipeline import disjoint_blocks, finite_fraction, minute_medians


class ParsingTests(unittest.TestCase):
    def test_decimal_is_exact_and_nonfinite_is_rejected(self) -> None:
        self.assertEqual(finite_fraction("0.1"), F(1, 10))
        self.assertIsNone(finite_fraction("nan"))
        self.assertIsNone(finite_fraction(""))

    def test_window_validity_and_exact_minute_median(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "track.csv.gz"
            with gzip.open(path, "wt", newline="", encoding="utf-8") as handle:
                writer = csv.writer(handle)
                writer.writerow(["Time", "MAP"])
                writer.writerow(["99.9", "80"])
                writer.writerow(["100", "60"])
                writer.writerow(["119", "80"])
                writer.writerow(["159.9", "200"])
                writer.writerow(["160", "100"])
                writer.writerow(["220", "120"])
            values = minute_medians(path, F(100), minutes=2)
        self.assertEqual(values, (F(70), F(100)))


class BlockingTests(unittest.TestCase):
    def test_blocks_are_disjoint_and_leave_remainder(self) -> None:
        records = [
            LongitudinalRecord(
                subjectid=str(index),
                caseid=str(index),
                minutes=tuple([F(80)] * 240),
                target=F(index, 10),
                coverage=F(1),
            )
            for index in range(10)
        ]
        blocks, remainder = disjoint_blocks(records, "salt", block_size=4)
        identifiers = [record.subjectid for block in blocks for record in block]
        self.assertEqual(len(blocks), 2)
        self.assertEqual(len(remainder), 2)
        self.assertEqual(len(identifiers), len(set(identifiers)))
        self.assertFalse(set(identifiers) & {record.subjectid for record in remainder})


if __name__ == "__main__":
    unittest.main()
