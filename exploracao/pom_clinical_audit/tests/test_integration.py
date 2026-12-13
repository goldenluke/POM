from __future__ import annotations

import unittest
from fractions import Fraction as F
from pathlib import Path

from pom_audit.data import load_challenge_2012_set, load_eicu_demo, load_mimic_demo
from pom_audit.design import partition_records
from pom_audit.empirical_availability import empirical_mask_distribution, load_mimic_availability


WORKSPACE = Path(__file__).resolve().parents[2]


class PublicDemoIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mimic = load_mimic_demo(
            WORKSPACE / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2"
        )
        cls.eicu = load_eicu_demo(
            WORKSPACE / "eicu_demo" / "eicu-crd-demo-2.0.1"
        )

    def test_frozen_cohort_counts(self) -> None:
        self.assertEqual(len(self.mimic.records), 49)
        self.assertEqual(len(self.eicu.records), 1165)

    def test_every_history_meets_density_and_bin_contract(self) -> None:
        for cohort in (self.mimic, self.eicu):
            for record in cohort.records:
                self.assertGreaterEqual(len(record.measurements), 8)
                self.assertTrue(all(record.bins))
                self.assertTrue(all(20 <= measurement.value <= 200 for measurement in record.measurements))

    def test_partitions_are_patient_disjoint(self) -> None:
        partitions = partition_records(self.mimic.records, 20261210)
        identities = [{record.patient_id for record in part} for part in partitions.values()]
        self.assertFalse(identities[0] & identities[1])
        self.assertFalse(identities[0] & identities[2])
        self.assertFalse(identities[1] & identities[2])


class Challenge2012IntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        root = WORKSPACE / "physionet2012" / "data"
        cls.cohorts = {
            name: load_challenge_2012_set(root / name, 8, 20, 200)
            for name in ("set-a", "set-b", "set-c")
        }

    def test_frozen_source_counts(self) -> None:
        expected = {"set-a": 1597, "set-b": 1579, "set-c": 1550}
        self.assertEqual(
            {name: len(cohort.records) for name, cohort in self.cohorts.items()},
            expected,
        )
        self.assertTrue(all(cohort.flow["record_files"] == 4000 for cohort in self.cohorts.values()))

    def test_every_challenge_record_meets_contract(self) -> None:
        for cohort in self.cohorts.values():
            for record in cohort.records:
                self.assertGreaterEqual(len(record.measurements), 8)
                self.assertTrue(all(record.bins))
                self.assertTrue(all(20 <= measurement.value <= 200 for measurement in record.measurements))


class AvailabilityIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cohort = load_mimic_availability(
            WORKSPACE / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2"
        )

    def test_availability_cohort_matches_acquisition_eligible_cohort(self) -> None:
        self.assertEqual(len(self.cohort.records), 49)
        self.assertEqual(self.cohort.flow["selected_events_without_resolved_storetime"], 0)
        self.assertTrue(all(len(record.packet_completion_seconds) == 4 for record in self.cohort.records))

    def test_observed_channel_contains_partial_masks(self) -> None:
        distribution = empirical_mask_distribution(self.cohort.records, 60)
        self.assertEqual(sum(distribution.values(), F(0)), 1)
        self.assertTrue(any(mask not in {0, 15} for mask in distribution))


if __name__ == "__main__":
    unittest.main()
