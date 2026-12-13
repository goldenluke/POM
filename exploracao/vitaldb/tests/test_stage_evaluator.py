from __future__ import annotations

import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

from analysis_core import LongitudinalRecord
from stage_evaluator import StageEvaluator, select_method


class StageEvaluatorTests(unittest.TestCase):
    def test_validation_bundle_resumes_and_method_selection_is_exact(self) -> None:
        block = tuple(
            LongitudinalRecord(
                subjectid=str(index),
                caseid=str(index),
                minutes=tuple(F(20 + 70 * (minute % 3)) for minute in range(240)),
                target=F(index, 3),
                coverage=F(1),
            )
            for index in range(3)
        )
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            evaluator = StageEvaluator("validation", [block], "protocol", root=root)
            first = evaluator((2, 2, 1, 1, 1, 1, 0, 0))
            second = evaluator((1, 1, 1, 1, 1, 1, 1, 1))
            resumed = StageEvaluator("validation", [block], "protocol", root=root)(
                (2, 2, 1, 1, 1, 1, 0, 0)
            )
        self.assertEqual(first["mean_risk"], resumed["mean_risk"])
        catalog = [
            {"allocation": list(first["allocation"]), "methods": ["guided"]},
            {"allocation": list(second["allocation"]), "methods": ["guided"]},
        ]
        selected = select_method(
            catalog,
            {first["allocation"]: first, second["allocation"]: second},
            "guided",
        )
        self.assertEqual(
            (selected["mean_risk"], selected["allocation"]),
            min((first["mean_risk"], first["allocation"]), (second["mean_risk"], second["allocation"])),
        )


if __name__ == "__main__":
    unittest.main()
