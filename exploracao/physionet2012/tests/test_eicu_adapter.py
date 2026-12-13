import csv
import gzip
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.eicu_adapter import load_eicu_records
from src.loader import ChallengeRecord, Observation
from src.validation import run_site_validation


def _write(path: Path, fields: list[str], rows: list[list[object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(path, "wt", encoding="utf-8", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(fields)
        writer.writerows(rows)


class EicuAdapterTest(unittest.TestCase):
    def test_first_unit_window_outcome_and_temperature_conversion(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            patient_fields = [
                "patientunitstayid", "patienthealthsystemstayid", "hospitalid",
                "unitvisitnumber", "unitdischargeoffset", "hospitaldischargestatus", "uniquepid",
            ]
            _write(root / "patient.csv.gz", patient_fields, [
                [100, 10, 1, 1, 3000, "Expired", "p1"],
                [101, 10, 1, 2, 3000, "Expired", "p1"],
                [200, 20, 2, 1, 3000, "Alive", "p2"],
            ])
            _write(root / "lab.csv.gz", ["patientunitstayid", "labresultoffset", "labname", "labresult"], [
                [100, 60, "creatinine", 2.0], [200, 60, "BUN", 30],
            ])
            _write(
                root / "vitalPeriodic.csv.gz",
                ["patientunitstayid", "observationoffset", "temperature", "heartrate", "respiration"],
                [[100, 120, 98.6, 90, 18], [101, 120, 37, 80, 16], [200, 1440, 37, 75, 17]],
            )
            _write(
                root / "vitalAperiodic.csv.gz",
                ["patientunitstayid", "observationoffset", "noninvasivesystolic"],
                [[200, 180, 120]],
            )
            _write(
                root / "intakeOutput.csv.gz",
                ["patientunitstayid", "intakeoutputoffset", "celllabel", "cellvaluenumeric"],
                [[200, 240, "Urine", 250]],
            )

            records, report = load_eicu_records(root, input_hours=24)
            self.assertEqual([record.record_id for record in records], [100, 200])
            self.assertEqual([record.outcome for record in records], [1, 0])
            self.assertEqual(report["hospital_count"], 2)
            self.assertEqual(report["selected_first_stays_before_limit"], 2)
            first = records[0]
            temperature = next(event.value for event in first.observations if event.parameter == "Temp")
            self.assertAlmostEqual(temperature, 37.0)
            second = records[1]
            self.assertFalse(any(event.parameter == "HR" for event in second.observations))
            self.assertTrue(any(event.parameter == "Urine" for event in second.observations))

            limited_a, limited_report = load_eicu_records(root, input_hours=24, record_limit=1, selection_seed=7)
            limited_b, _ = load_eicu_records(root, input_hours=24, record_limit=1, selection_seed=7)
            self.assertEqual([record.record_id for record in limited_a], [record.record_id for record in limited_b])
            self.assertEqual(limited_report["selected_first_stays_before_limit"], 2)
            self.assertEqual(limited_report["selected_first_stays_per_hospital_admission"], 1)
            self.assertEqual(limited_report["record_limit"], 1)

    def test_site_validation_uses_only_sites_with_both_classes(self):
        records = [
            ChallengeRecord(
                record_id=index,
                observations=(Observation(10, "HR", 60.0 + index),),
                outcome=index % 2,
                site_id="A",
            )
            for index in range(8)
        ]
        records.extend([
            ChallengeRecord(
                record_id=100 + index,
                observations=(Observation(10, "HR", 70.0 + index),),
                outcome=0,
                site_id="B",
            )
            for index in range(8)
        ])
        result = run_site_validation(
            records,
            n_blocks_per_site=1,
            block_size=8,
            parameters=("HR",),
            quantization={"HR": 1.0},
        )
        self.assertEqual(result["sites_available"], 2)
        self.assertEqual(result["sites_eligible"], 1)
        self.assertIn("A", result["sites"])
        self.assertIn("B", result["excluded"])


if __name__ == "__main__":
    unittest.main()
