from __future__ import annotations

import unittest
from fractions import Fraction as F

from analysis_core import LongitudinalRecord
from predictive_models import representation_features


class PredictiveFeatureTests(unittest.TestCase):
    def test_marginal_code_probabilities_have_fixed_dimension_and_normalize(self) -> None:
        record = LongitudinalRecord(
            subjectid="x",
            caseid="x",
            minutes=tuple(F(20) if minute % 2 else F(160) for minute in range(240)),
            target=F(1, 2),
            coverage=F(1),
        )
        allocation = (2, 2, 1, 1, 1, 1, 0, 0)
        row = representation_features([record], allocation)[0]
        self.assertEqual(len(row), 16)
        offsets = [4, 4, 2, 2, 2, 2]
        start = 0
        for width in offsets:
            self.assertAlmostEqual(sum(row[start : start + width]), 1.0)
            start += width


if __name__ == "__main__":
    unittest.main()
