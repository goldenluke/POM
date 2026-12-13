import tempfile
import unittest
from pathlib import Path

import numpy as np
from scipy.io import savemat

from physionet2012.src.loader import ChallengeRecord, Observation
from physionet2012.src.physionet2009_adapter import load_physionet2009_records
from physionet2012.src.physionet2015_adapter import load_physionet2015_records, parse_header
from physionet2012.src.validation import (
    _block_analysis,
    _fixed_kernel_target_analyzer,
    _window,
    run_disjoint_aggregate_permutation_test,
    run_permutation_test,
)


class PublicSignalAdaptersTest(unittest.TestCase):
    def test_fixed_kernel_permutation_analyzer_matches_full_recomputation(self):
        records = [
            ChallengeRecord(1, (Observation(0, "HR", 70), Observation(1, "HR", 80)), 0),
            ChallengeRecord(2, (Observation(0, "HR", 75), Observation(1, "HR", 85)), 0),
            ChallengeRecord(3, (Observation(0, "HR", 70), Observation(1, "HR", 90)), 1),
            ChallengeRecord(4, (Observation(0, "HR", 75), Observation(1, "HR", 95)), 1),
        ]
        quantization = {"HR": 5.0}
        identifiers, _, analyze = _fixed_kernel_target_analyzer(
            records, "uniform_observation", 24.0, ("HR",), quantization,
        )
        self.assertEqual(identifiers, [1, 2, 3, 4])
        for assignment in ([0, 0, 1, 1], [0, 1, 0, 1]):
            optimized = analyze(assignment)
            reference = _block_analysis(
                records, "uniform_observation", 24.0, ("HR",), quantization,
                target_override=assignment,
            )
            self.assertEqual(optimized["delta_lower_exact"], reference["delta_lower_exact"])
            self.assertEqual(optimized["delta_upper_exact"], reference["delta_upper_exact"])
            self.assertEqual(optimized["collective_status"], reference["collective_status"])
        assignment = [0, 0, 1, 1]
        complement = [1 - value for value in assignment]
        self.assertEqual(analyze(assignment), analyze(complement))

    def test_permutation_calibration_and_complement_symmetry(self):
        records = [
            ChallengeRecord(1, (Observation(0, "HR", 70), Observation(1, "HR", 80)), 0),
            ChallengeRecord(2, (Observation(0, "HR", 75), Observation(1, "HR", 85)), 0),
            ChallengeRecord(3, (Observation(0, "HR", 70), Observation(1, "HR", 90)), 1),
            ChallengeRecord(4, (Observation(0, "HR", 75), Observation(1, "HR", 95)), 1),
        ]
        result = run_permutation_test(
            records,
            n_blocks=1,
            block_size=4,
            input_hours=24.0,
            parameters=("HR",),
            quantization={"HR": 5.0},
            modes=("uniform_observation",),
        )["modes"]["uniform_observation"]
        block = result["block_summaries"][0]
        self.assertEqual(block["null_assignments"], 5)
        self.assertEqual(block["complement_symmetry"]["pairs_audited"], 3)
        self.assertTrue(block["complement_symmetry"]["complete_for_all_assignments"])
        self.assertEqual(block["complement_symmetry"]["max_delta_lower_difference_exact"], "0")
        self.assertEqual(block["complement_symmetry"]["max_delta_upper_difference_exact"], "0")
        self.assertEqual(block["complement_symmetry"]["status_mismatches"], 0)
        self.assertEqual(block["balanced_assignments_including_observed"], 6)
        self.assertEqual(block["partitions_modulo_global_complement"], 3)
        self.assertAlmostEqual(block["minimum_attainable_one_sided_p_under_complement_symmetry"], 1 / 3)
        self.assertIsNotNone(block["e_pom_lower"])
        self.assertIsNotNone(block["permutation_p_two_sided_centered"])

        aggregate = run_disjoint_aggregate_permutation_test(
            records,
            n_blocks=1,
            block_size=4,
            input_hours=24.0,
            parameters=("HR",),
            quantization={"HR": 5.0},
        )
        self.assertEqual(aggregate["protocol"]["blocks_used"], 1)
        self.assertEqual(aggregate["protocol"]["joint_distribution"], "exact")
        self.assertEqual(aggregate["protocol"]["joint_draws"], 6)
        self.assertIn("IEEE 754 binary64", aggregate["protocol"]["aggregate_numeric_precision"])
        self.assertNotIn("observed_mean_delta_lower_exact", aggregate)
        self.assertIn("observed_delta_lower_exact", aggregate["block_details"][0])
        self.assertEqual(aggregate["block_details"][0]["partitions_modulo_global_complement"], 3)

    def test_trailing_window_selects_most_recent_observations(self):
        record = ChallengeRecord(
            record_id=1,
            observations=tuple(Observation(float(minute), "HR", 80.0) for minute in range(600)),
            outcome=0,
            window_alignment="trailing",
        )
        selected = _window(record, 2.0, ("HR",))
        self.assertEqual(len(selected), 120)
        self.assertEqual(selected[0].minutes, 480.0)
        self.assertEqual(selected[-1].minutes, 599.0)

    def test_challenge2009_wfdb_format16_and_official_answer(self):
        with tempfile.TemporaryDirectory() as temporary:
            data = Path(temporary) / "data"
            root = data / "numerics_b"
            root.mkdir(parents=True)
            (data / "event-1-answers.txt").write_text("101\tH\n", encoding="utf-8")
            (data / "event-2-answers.txt").write_text("", encoding="utf-8")
            (root / "101bn.hea").write_text(
                "101bn 2 1 120\n"
                "101bn.dat 16 1(0)/bpm 16 0 80 0 0 HR\n"
                "101bn.dat 16 1(0)/mmHg 16 0 70 0 0 ABP Mean\n",
                encoding="utf-8",
            )
            values = np.tile(np.asarray([80, 70], dtype="<i2"), (120, 1))
            values.tofile(root / "101bn.dat")
            records, report = load_physionet2009_records(
                root, data / "event-1-answers.txt",
            )
            self.assertEqual(len(records), 1)
            self.assertEqual(records[0].outcome, 1)
            self.assertEqual(len(records[0].observations), 4)
            self.assertEqual(report["outcome_counts"], {1: 1})

    def test_challenge2015_uses_only_five_prealarm_minutes(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            samples = 82_500
            (root / "a103l.hea").write_text(
                "a103l 2 250 82500\n"
                "a103l.mat 16+24 1000/mV 16 0 100 0 0 II\n"
                "a103l.mat 16+24 100/NU 16 0 50 0 0 PLETH\n"
                "#Asystole\n#True alarm\n",
                encoding="utf-8",
            )
            matrix = np.vstack([
                np.full(samples, 100, dtype=np.int16),
                np.full(samples, 50, dtype=np.int16),
            ])
            matrix[:, 75_000:] = 30_000
            savemat(root / "a103l.mat", {"val": matrix})
            records, report = load_physionet2015_records(root)
            self.assertEqual(len(records), 1)
            self.assertEqual(records[0].outcome, 1)
            self.assertEqual(len(records[0].observations), 600)
            self.assertEqual({item.parameter for item in records[0].observations}, {"ECG", "PLETH"})
            self.assertEqual(report["alarm_type_outcome_counts"], {"Asystole|1": 1})

    def test_challenge2015_rejects_unmapped_channels(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "a103s.hea"
            path.write_text(
                "a103s 1 250 75000\n"
                "a103s.mat 16+24 1000/mV 16 0 100 0 0 UNKNOWN\n"
                "#Asystole\n#False alarm\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "não mapeado"):
                parse_header(path)


if __name__ == "__main__":
    unittest.main()
