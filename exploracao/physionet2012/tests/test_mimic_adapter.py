import csv
import gzip
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.mimic_adapter import load_mimic_iv_records


def _write_gzip_csv(path: Path, fields: list[str], rows: list[list[object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(path, "wt", encoding="utf-8", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(fields)
        writer.writerows(rows)


class MimicAdapterTest(unittest.TestCase):
    def test_first_stay_outcome_window_and_temperature_conversion(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            _write_gzip_csv(
                root / "hosp" / "admissions.csv.gz",
                ["subject_id", "hadm_id", "hospital_expire_flag"],
                [[1, 10, 1], [2, 20, 0]],
            )
            _write_gzip_csv(
                root / "icu" / "icustays.csv.gz",
                ["subject_id", "hadm_id", "stay_id", "intime", "outtime"],
                [
                    [1, 10, 100, "2100-01-01 00:00:00", "2100-01-03 00:00:00"],
                    [1, 10, 101, "2100-02-01 00:00:00", "2100-02-03 00:00:00"],
                    [2, 20, 200, "2100-01-01 00:00:00", "2100-01-03 00:00:00"],
                ],
            )
            _write_gzip_csv(
                root / "hosp" / "labevents.csv.gz",
                ["hadm_id", "itemid", "charttime", "valuenum"],
                [[10, 50912, "2100-01-01 01:00:00", 2.5], [20, 51006, "2100-01-01 02:00:00", 30]],
            )
            _write_gzip_csv(
                root / "icu" / "chartevents.csv.gz",
                ["stay_id", "itemid", "charttime", "valuenum"],
                [
                    [100, 223761, "2100-01-01 03:00:00", 98.6],
                    [100, 220045, "2100-01-02 00:00:00", 90],
                    [200, 220210, "2100-01-01 04:00:00", 18],
                ],
            )
            _write_gzip_csv(
                root / "icu" / "outputevents.csv.gz",
                ["stay_id", "itemid", "charttime", "value"],
                [[200, 226559, "2100-01-01 05:00:00", 250]],
            )

            records, report = load_mimic_iv_records(root, input_hours=24)
            self.assertEqual([record.record_id for record in records], [100, 200])
            self.assertEqual([record.outcome for record in records], [1, 0])
            self.assertEqual(report["selected_first_stays"], 2)
            self.assertEqual(report["selected_first_stays_before_limit"], 2)
            first = records[0]
            self.assertFalse(any(observation.parameter == "HR" for observation in first.observations))
            temperature = next(observation.value for observation in first.observations if observation.parameter == "Temp")
            self.assertAlmostEqual(temperature, 37.0)

            limited_a, limited_report = load_mimic_iv_records(root, input_hours=24, record_limit=1, selection_seed=7)
            limited_b, _ = load_mimic_iv_records(root, input_hours=24, record_limit=1, selection_seed=7)
            self.assertEqual([record.record_id for record in limited_a], [record.record_id for record in limited_b])
            self.assertEqual(limited_report["selected_first_stays_before_limit"], 2)
            self.assertEqual(limited_report["selected_first_stays"], 1)
            self.assertEqual(limited_report["record_limit"], 1)


if __name__ == "__main__":
    unittest.main()
