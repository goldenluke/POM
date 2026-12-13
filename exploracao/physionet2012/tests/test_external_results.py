import hashlib
import importlib.util
import json
import unittest
from pathlib import Path


class ExternalResultsTest(unittest.TestCase):
    def setUp(self):
        self.project = Path(__file__).resolve().parents[1]
        self.workspace = self.project.parent
        self.summary = json.loads((self.project / "results_external_validation_summary.json").read_text(encoding="utf-8"))

    def _json(self, relative: str) -> dict:
        return json.loads((self.workspace / relative).read_text(encoding="utf-8"))

    @staticmethod
    def _sha256(path: Path) -> str:
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        return digest.hexdigest()

    def test_materialized_external_results_match_summary(self):
        cohorts = self.summary["cohorts"]

        set_b = self._json("physionet2012/results_set_b_100/results.json")
        self.assertEqual(set_b["modes"]["uniform_observation"]["summary"]["status_counts"]["collective_excess_certified"], 99)
        self.assertEqual(set_b["sampling_comparison"]["simple_random"]["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"], 73)

        set_c = self._json("physionet2012/results_set_c_100/results.json")
        self.assertEqual(set_c["protocol"]["seed"], self.summary["common_protocol"]["seed"])
        self.assertEqual(set_c["records_eligible"], cohorts["challenge_2012_set_c"]["records_eligible"])
        self.assertEqual(set_c["modes"]["uniform_observation"]["summary"]["status_counts"]["collective_excess_certified"], 99)
        self.assertEqual(set_c["sampling_comparison"]["simple_random"]["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"], 68)
        self.assertEqual(set_c["sampling_comparison"]["disjoint_stratified"]["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"], 100)

        for cohort, path in (
            ("challenge_2009_test_a_b", "physionet2012/results_challenge2009_100/results.json"),
            ("challenge_2012_set_a", "physionet2012/results_permutation_20_exact/results.json"),
            ("challenge_2012_set_b", "physionet2012/results_set_b_permutation_20_exact/results.json"),
            ("challenge_2012_set_c", "physionet2012/results_set_c_permutation_20_exact/results.json"),
            ("challenge_2015_stratified_sample", "physionet2012/results_challenge2015_100/results.json"),
            ("challenge_2019_set_a", "physionet2012/results_challenge2019_a_100/results.json"),
            ("challenge_2019_set_b", "physionet2012/results_challenge2019_b_100/results.json"),
            ("mimic_iv_demo", "physionet2012/results_mimic_demo_permutation_20_exact/results.json"),
            ("eicu_demo", "physionet2012/results_eicu_demo_permutation_20_exact/results.json"),
        ):
            result = self._json(path)["permutation_test"]["modes"]["uniform_observation"]
            declared = cohorts[cohort]["permutation"]
            self.assertEqual(result["null"]["assignments"], declared["null_assignments"])
            self.assertEqual(result["null"]["certified_collective"], declared["null_certificates"])
            self.assertAlmostEqual(result["observed"]["median_delta_lower"], declared["observed_delta_median"])
            self.assertAlmostEqual(result["null"]["median_delta_lower"], declared["null_delta_median"])
            self.assertAlmostEqual(result["median_permutation_p_upper"], declared["median_one_sided_p"])
            self.assertAlmostEqual(
                result["median_permutation_p_two_sided_doubled_tail"],
                declared["median_two_sided_p"],
            )
            self.assertAlmostEqual(result["median_e_pom_lower"], declared["median_e_pom_lower"])
            self.assertAlmostEqual(result["median_z_pom_lower"], declared["median_z_pom_lower"])
            self.assertEqual(result["blocks_e_pom_positive"], declared["blocks_e_pom_positive"])
            self.assertEqual(result["blocks_e_pom_negative"], declared["blocks_e_pom_negative"])
            symmetry = result["complement_symmetry"]
            declared_symmetry = declared["complement_symmetry"]
            self.assertEqual(symmetry["pairs_audited"], declared_symmetry["pairs_audited"])
            self.assertEqual(
                symmetry["max_delta_lower_difference_exact"],
                declared_symmetry["max_delta_difference_exact"],
            )
            self.assertEqual(symmetry["status_mismatches"], declared_symmetry["status_mismatches"])

        for cohort, path in (
            ("challenge_2009_test_a_b", "physionet2012/results_challenge2009_aggregate/results.json"),
            ("challenge_2012_set_a", "physionet2012/results_set_a_aggregate/results.json"),
            ("challenge_2012_set_b", "physionet2012/results_set_b_aggregate/results.json"),
            ("challenge_2012_set_c", "physionet2012/results_set_c_aggregate/results.json"),
            ("challenge_2015_stratified_sample", "physionet2012/results_challenge2015_aggregate/results.json"),
            ("challenge_2019_set_a", "physionet2012/results_challenge2019_a_aggregate/results.json"),
            ("challenge_2019_set_b", "physionet2012/results_challenge2019_b_aggregate/results.json"),
            ("mimic_iv_demo", "physionet2012/results_mimic_demo_aggregate/results.json"),
            ("eicu_demo", "physionet2012/results_eicu_demo_aggregate/results.json"),
        ):
            result = self._json(path)["aggregate_permutation_test"]
            declared = cohorts[cohort]["aggregate_permutation"]
            protocol = result["protocol"]
            self.assertEqual(protocol["blocks_used"], declared["blocks_disjoint"])
            self.assertEqual(protocol["joint_distribution"], declared["joint_distribution"])
            self.assertEqual(protocol["positions"], protocol["unique_records"])
            self.assertEqual(protocol["reused_records"], 0)
            self.assertIn("IEEE 754 binary64", protocol["aggregate_numeric_precision"])
            self.assertAlmostEqual(result["observed_mean_delta_lower"], declared["observed_mean_delta_lower"])
            self.assertAlmostEqual(result["null_mean_delta_lower"], declared["null_mean_delta_lower"])
            self.assertAlmostEqual(result["e_pom_lower"], declared["e_pom_lower"])
            self.assertAlmostEqual(result["z_pom_lower"], declared["z_pom_lower"])
            self.assertAlmostEqual(result["permutation_p_upper"], declared["p_upper"])
            self.assertAlmostEqual(result["permutation_p_lower"], declared["p_lower"])
            self.assertAlmostEqual(
                result["permutation_p_two_sided_doubled_tail"], declared["p_two_sided"]
            )

        for cohort, path in (
            ("challenge_2009_test_a_b", "physionet2012/results_challenge2009_100/results.json"),
            ("challenge_2015_stratified_sample", "physionet2012/results_challenge2015_100/results.json"),
        ):
            result = self._json(path)
            declared = cohorts[cohort]
            self.assertEqual(result["records_eligible"], declared["records_eligible"])
            self.assertEqual(result["target"], declared["target"])
            uniform = result["modes"]["uniform_observation"]["summary"]["status_counts"]
            self.assertEqual(
                f'{uniform["collective_excess_certified"]}/{result["protocol"]["blocks_returned"]}',
                declared["stratified_certificates"],
            )
            simple = result["sampling_comparison"]["simple_random"]
            self.assertEqual(
                f'{simple["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"]}/{simple["protocol"]["blocks_returned"]}',
                declared["simple_random_certificates"],
            )
            self.assertEqual(simple["protocol"]["homogeneous_blocks"], declared["simple_random_homogeneous_blocks"])
            disjoint = result["sampling_comparison"]["disjoint_stratified"]
            self.assertTrue(disjoint["capacity_limited"])
            self.assertEqual(disjoint["protocol"]["blocks_returned"], declared["disjoint_capacity_blocks"])
            self.assertEqual(
                f'{disjoint["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"]}/{disjoint["protocol"]["blocks_returned"]}',
                declared["disjoint_stratified_certificates"],
            )

        for cohort, path in (
            ("challenge_2019_set_a", "physionet2012/results_challenge2019_a_100/results.json"),
            ("challenge_2019_set_b", "physionet2012/results_challenge2019_b_100/results.json"),
        ):
            result = self._json(path)
            declared = cohorts[cohort]
            self.assertEqual(result["records_eligible"], declared["records_eligible"])
            self.assertEqual(result["target"], declared["target"])
            self.assertEqual(
                f'{result["modes"]["uniform_observation"]["summary"]["status_counts"]["collective_excess_certified"]}/100',
                declared["stratified_certificates"],
            )
            self.assertEqual(
                f'{result["sampling_comparison"]["simple_random"]["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"]}/100',
                declared["simple_random_certificates"],
            )
            self.assertEqual(
                f'{result["sampling_comparison"]["disjoint_stratified"]["modes"]["uniform_observation"]["status_counts"]["collective_excess_certified"]}/100',
                declared["disjoint_stratified_certificates"],
            )
            self.assertEqual(
                result["sampling_comparison"]["simple_random"]["protocol"]["homogeneous_blocks"],
                declared["simple_random_homogeneous_blocks"],
            )

        for cohort, path in (
            ("challenge_2009_test_a_b", "physionet2012/results_challenge2009_100/independent_lp.json"),
            ("challenge_2015_stratified_sample", "physionet2012/results_challenge2015_100/independent_lp.json"),
            ("challenge_2019_set_a", "physionet2012/results_challenge2019_a_100/independent_lp.json"),
            ("challenge_2019_set_b", "physionet2012/results_challenge2019_b_100/independent_lp.json"),
        ):
            comparison = self._json(path)["comparison_with_reference"]["uniform_observation"]
            declared = cohorts[cohort]["independent_lp"]
            self.assertTrue(comparison["block_identity_matches"])
            self.assertEqual(comparison["block_identity_matches"], declared["block_identity_matches"])
            self.assertEqual(comparison["classification_divergences"], declared["classification_divergences"])
            self.assertAlmostEqual(comparison["max_global_difference"], declared["max_global_difference"])
            self.assertAlmostEqual(comparison["max_pair_upper_difference"], declared["max_pair_difference"])
            self.assertAlmostEqual(comparison["max_delta_difference"], declared["max_delta_difference"])

        site = self._json("physionet2012/results_eicu_demo_sites/results.json")["site_validation"]
        declared_site = cohorts["eicu_demo"]["within_site_replication"]
        self.assertEqual(site["sites_available"], declared_site["sites_available"])
        self.assertEqual(site["sites_eligible"], declared_site["sites_eligible"])
        self.assertEqual(site["summary"]["sites_with_all_uniform_blocks_certified"], declared_site["sites_with_all_blocks_certified"])

    def test_set_b_download_hashes_match_manifest(self):
        declared = self.summary["cohorts"]["challenge_2012_set_b"]["source_sha256"]
        for name, expected in (
            ("set-b.zip", declared["set_b_zip"]),
            ("Outcomes-b.txt", declared["outcomes_b"]),
        ):
            digest = hashlib.sha256((self.project / "data" / name).read_bytes()).hexdigest()
            self.assertEqual(digest, expected)

    def test_set_c_download_hashes_match_manifest(self):
        declared = self.summary["cohorts"]["challenge_2012_set_c"]["source_sha256"]
        for name, expected in (
            ("set-c.tar.gz", declared["set_c_archive"]),
            ("Outcomes-c.txt", declared["outcomes_c"]),
        ):
            digest = hashlib.sha256((self.project / "data" / name).read_bytes()).hexdigest()
            self.assertEqual(digest, expected)

        spec = importlib.util.spec_from_file_location("physionet_main", self.project / "main.py")
        module = importlib.util.module_from_spec(spec)
        assert spec.loader is not None
        spec.loader.exec_module(module)
        self.assertEqual(module.challenge_source_archive(self.project / "data" / "set-c"), self.project / "data" / "set-c.tar.gz")

    def test_restricted_full_cohorts_are_not_reported_as_executed(self):
        self.assertIn("mimic_iv_full", self.summary["not_executed"])
        self.assertIn("eicu_full", self.summary["not_executed"])
        self.assertEqual(self.summary["access_audit"]["mimic_iv_3_1_admissions_http_status_without_credentials"], 403)
        self.assertEqual(self.summary["access_audit"]["eicu_2_0_patient_http_status_without_credentials"], 403)

    def test_challenge_2019_manifest_matches_materialized_results(self):
        manifest_path = self.workspace / "physionet2019" / "data" / "download_manifest.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["sets"]["A"]["objects"], 20336)
        self.assertEqual(manifest["sets"]["B"]["objects"], 20000)
        self.assertEqual(len(list((manifest_path.parent / "training_setA").glob("*.psv"))), 20336)
        self.assertEqual(len(list((manifest_path.parent / "training_setB").glob("*.psv"))), 20000)
        for cohort, set_name in (("challenge_2019_set_a", "A"), ("challenge_2019_set_b", "B")):
            self.assertEqual(
                manifest["sets"][set_name]["inventory_sha256"],
                self.summary["cohorts"][cohort]["source_inventory_sha256"],
            )
        digest = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
        self.assertEqual(digest, self.summary["access_audit"]["challenge_2019_download_manifest_sha256"])

    def test_open_signal_manifests_match_materialized_files(self):
        cases = (
            (
                "challenge_2009_test_a_b",
                self.workspace / "physionet2009" / "data" / "download_manifest.json",
                50,
                102,
            ),
            (
                "challenge_2015_stratified_sample",
                self.workspace / "physionet2015" / "data" / "download_manifest.json",
                175,
                350,
            ),
        )
        for cohort, manifest_path, expected_records, expected_files in cases:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            declared = self.summary["cohorts"][cohort]
            self.assertEqual(self._sha256(manifest_path), declared["source_manifest_sha256"])
            self.assertEqual(len(manifest["files"]), expected_files)
            if cohort == "challenge_2009_test_a_b":
                self.assertEqual(manifest["records"], expected_records)
            else:
                self.assertEqual(len(manifest["selection"]["selected_records"]), expected_records)
            for relative, metadata in manifest["files"].items():
                materialized = manifest_path.parent / relative
                self.assertTrue(materialized.is_file(), str(materialized))
                self.assertEqual(materialized.stat().st_size, metadata["bytes"])
                self.assertEqual(self._sha256(materialized), metadata["sha256"])


if __name__ == "__main__":
    unittest.main()
