import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "codigo"))
sys.path.insert(0, str(ROOT))

from src.loader import load_training_set
from src.validation import build_empirical_kernel, run_permutation_test, run_validation


class ChallengeTest(unittest.TestCase):
    def _fixture(self, directory: Path) -> tuple[Path, Path]:
        outcome = directory / "Outcomes-a.txt"
        outcome.write_text("RecordID,SAPS-I,SOFA,Length_of_stay,Survival,In-hospital_death\n" + "\n".join(f"{index},1,1,3,-1,{index % 2}" for index in range(1, 5)) + "\n", encoding="utf-8")
        for index in range(1, 5):
            (directory / f"{index}.txt").write_text("Time,Parameter,Value\n" + f"00:00,RecordID,{index}\n" + f"00:10,HR,{60 + index}\n" + f"01:10,HR,{70 + index}\n" + f"02:10,Temp,{36 + index / 10}\n", encoding="utf-8")
        return directory, outcome

    def test_loader_and_empirical_kernel(self):
        with tempfile.TemporaryDirectory() as temporary:
            root, outcomes = self._fixture(Path(temporary))
            records = load_training_set(root, outcomes)
            kernel, alphabet, metadata = build_empirical_kernel(records, "uniform_observation", parameters=("HR",), quantization={"HR": 1.0})
            self.assertEqual(len(records), 4)
            self.assertEqual(len(kernel), 4)
            self.assertEqual(len(alphabet), 8)
            self.assertTrue(all(sum(row) == 1 for row in kernel))
            self.assertEqual(metadata["histories"], 4)

    def test_deterministic_control_is_deterministic(self):
        with tempfile.TemporaryDirectory() as temporary:
            root, outcomes = self._fixture(Path(temporary))
            records = load_training_set(root, outcomes)
            kernel, _, _ = build_empirical_kernel(records, "last_observation", parameters=("HR",))
            self.assertTrue(all(sum(value > 0 for value in row) == 1 for row in kernel))

    def test_run_validation_has_both_protocols(self):
        with tempfile.TemporaryDirectory() as temporary:
            root, outcomes = self._fixture(Path(temporary))
            records = load_training_set(root, outcomes)
            result = run_validation(records, n_blocks=2, block_size=4, seed=7, parameters=("HR",))
            self.assertEqual(set(result["modes"]), {"uniform_observation", "last_observation"})
            self.assertEqual(result["modes"]["uniform_observation"]["summary"]["blocks"], 2)

    def test_disjoint_stratified_sampling_does_not_reuse_records(self):
        with tempfile.TemporaryDirectory() as temporary:
            root, outcomes = self._fixture(Path(temporary))
            records = load_training_set(root, outcomes)
            result = run_validation(
                records,
                n_blocks=2,
                block_size=2,
                seed=7,
                parameters=("HR",),
                sampling_scheme="disjoint_stratified",
            )
            protocol = result["protocol"]
            self.assertEqual(protocol["sampling_scheme"], "disjoint_stratified")
            self.assertEqual(protocol["positions"], 4)
            self.assertEqual(protocol["unique_records"], 4)
            self.assertEqual(protocol["reused_records"], 0)
            self.assertEqual(protocol["homogeneous_blocks"], 0)
            self.assertEqual(protocol["replacement_count"], 0)

    def test_permutation_preserves_block_prevalence_and_excludes_observed_assignment(self):
        with tempfile.TemporaryDirectory() as temporary:
            root, outcomes = self._fixture(Path(temporary))
            records = load_training_set(root, outcomes)
            result = run_permutation_test(
                records,
                n_blocks=1,
                block_size=4,
                seed=7,
                parameters=("HR",),
                quantization={"HR": 1.0},
                permutation_count=None,
            )
            self.assertTrue(result["protocol"]["kernel_fixed_across_permutations"])
            self.assertEqual(result["protocol"]["permutation_excludes_observed_assignment"], True)
            for entry in result["modes"].values():
                self.assertEqual(entry["null"]["assignments"], 5)
                summary = entry["block_summaries"][0]
                self.assertEqual(summary["null_assignments"], 5)
                observed_count = sum(summary["observed_outcomes"])
                for row in entry["null_rows"]:
                    self.assertEqual(sum(row["outcomes"]), observed_count)
                    self.assertNotEqual(tuple(row["outcomes"]), tuple(summary["observed_outcomes"]))


if __name__ == "__main__":
    unittest.main()
