import csv
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.physionet2019_adapter import load_physionet2019_records


FIELDS = ["HR", "SBP", "Resp", "Temp", "Creatinine", "BUN", "ICULOS", "SepsisLabel"]


def _write_record(
    path: Path,
    hours: int,
    positive_from: int | None,
    temperature: float = 37.0,
    start_iculos: int = 1,
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=FIELDS, delimiter="|")
        writer.writeheader()
        for index in range(hours):
            writer.writerow({
                "HR": 80 + index,
                "SBP": 120,
                "Resp": 18,
                "Temp": temperature,
                "Creatinine": 1.1,
                "BUN": 20,
                "ICULOS": start_iculos + index,
                "SepsisLabel": int(positive_from is not None and index >= positive_from),
            })


class Physionet2019AdapterTest(unittest.TestCase):
    def test_prospective_landmark_exclusions_and_mapping(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "training_setA"
            _write_record(root / "p000001.psv", 30, None)
            _write_record(root / "p000002.psv", 30, 26)
            _write_record(root / "p000003.psv", 30, 10)
            _write_record(root / "p000004.psv", 20, None)
            _write_record(root / "p000005.psv", 30, None, temperature=150.0)
            _write_record(root / "p000006.psv", 21, 20, start_iculos=5)

            records, report = load_physionet2019_records(root, input_hours=24)

            self.assertEqual([record.record_id for record in records], [1, 2, 5, 6])
            self.assertEqual([record.outcome for record in records], [0, 1, 0, 1])
            self.assertTrue(all(event.minutes < 24 * 60 for record in records for event in record.observations))
            self.assertTrue(any(event.parameter == "NISysABP" for event in records[0].observations))
            self.assertFalse(any(event.parameter == "Temp" for event in records[2].observations))
            self.assertEqual(report["rejected_records"]["positive_label_in_input_window"], 1)
            self.assertEqual(report["rejected_records"]["no_followup_after_landmark"], 1)
            shifted = next(record for record in records if record.record_id == 6)
            self.assertEqual(min(event.minutes for event in shifted.observations), 4 * 60)
            self.assertEqual(report["outcome_counts"], {0: 2, 1: 2})
            self.assertEqual(report["cohort"], "A")

    def test_record_limit_is_reproducible(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "training_setB"
            for index in range(1, 7):
                _write_record(root / f"p{index:06d}.psv", 30, 26 if index % 2 else None)
            first, first_report = load_physionet2019_records(root, record_limit=3, selection_seed=7)
            second, _ = load_physionet2019_records(root, record_limit=3, selection_seed=7)
            self.assertEqual([record.record_id for record in first], [record.record_id for record in second])
            self.assertEqual(first_report["eligible_before_limit"], 6)
            self.assertEqual(first_report["selected_after_limit"], 3)


if __name__ == "__main__":
    unittest.main()
