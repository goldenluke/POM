from __future__ import annotations

import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

from analysis_core import LongitudinalRecord
from run_development import CandidateEvaluator, exact_payload, public_summary


class DevelopmentEvaluationTests(unittest.TestCase):
    def test_exact_payload_and_bundle_can_resume(self) -> None:
        records = tuple(
            LongitudinalRecord(
                subjectid=str(index),
                caseid=str(index),
                minutes=tuple(
                    F(40 + 40 * index) if minute % 2 == 0 else F(160 - 40 * index)
                    for minute in range(240)
                ),
                target=F(index, 2),
                coverage=F(1),
            )
            for index in range(3)
        )
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            evaluator = CandidateEvaluator([records], "protocol", root=root)
            first = evaluator((2, 2, 1, 1, 1, 1, 0, 0))
            resumed = CandidateEvaluator([records], "protocol", root=root)(
                (2, 2, 1, 1, 1, 1, 0, 0)
            )
        self.assertEqual(first["mean_risk"], resumed["mean_risk"])
        self.assertEqual(first["certificate_bundle_sha256"], resumed["certificate_bundle_sha256"])
        self.assertEqual(public_summary(first)["exact_blocks"], 1)
        self.assertEqual(exact_payload(F(2, 3)), "2/3")


if __name__ == "__main__":
    unittest.main()
