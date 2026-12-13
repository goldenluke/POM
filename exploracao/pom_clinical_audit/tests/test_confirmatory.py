from __future__ import annotations

import unittest

from pom_audit.confirmatory import assess_confirmatory_readiness


PROTOCOL = {
    "forbidden_sources": ["used"],
    "minimum_confirmatory_patients": 800,
    "minimum_confirmatory_blocks": 100,
}


class ConfirmatoryReadinessTests(unittest.TestCase):
    def test_missing_candidate_fails_closed(self) -> None:
        result = assess_confirmatory_readiness(PROTOCOL, None)
        self.assertFalse(result["ready"])
        self.assertEqual(result["decision"], "stop_without_confirmatory_analysis")

    def test_previously_used_source_is_rejected(self) -> None:
        candidate = {
            "source": "used",
            "availability_clock": True,
            "patient_identity": True,
            "eligible_patients": 800,
            "patient_disjoint_blocks": 100,
            "targets_opened": False,
            "source_sha256": "abc",
            "ethics_and_terms_cleared": True,
        }
        self.assertFalse(assess_confirmatory_readiness(PROTOCOL, candidate)["ready"])

    def test_complete_independent_candidate_is_authorized(self) -> None:
        candidate = {
            "source": "new",
            "availability_clock": True,
            "patient_identity": True,
            "eligible_patients": 800,
            "patient_disjoint_blocks": 100,
            "targets_opened": False,
            "source_sha256": "abc",
            "ethics_and_terms_cleared": True,
        }
        result = assess_confirmatory_readiness(PROTOCOL, candidate)
        self.assertTrue(result["ready"])
        self.assertEqual(result["decision"], "confirmatory_analysis_authorized")


if __name__ == "__main__":
    unittest.main()
