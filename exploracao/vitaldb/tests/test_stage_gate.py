from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from stage_gate import authorization, sha256


class StageGateTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        (self.root / "config").mkdir()
        self.protocol = self.root / "config" / "metadata_protocol.json"
        self.protocol.write_text("{}\n", encoding="utf-8")
        (self.root / "results").mkdir()
        (self.root / "results" / "protocol_manifest.json").write_text(
            json.dumps(
                {
                    "status": "protocol_frozen_before_track_values",
                    "protocol_sha256": sha256(self.protocol),
                    "files_sha256": {},
                }
            ),
            encoding="utf-8",
        )

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def write_freeze(self, name: str, payload: dict[str, str]) -> None:
        locked = self.root / "results" / f"{name}.artifact"
        locked.write_text("locked\n", encoding="utf-8")
        payload["files_sha256"] = {
            str(locked.relative_to(self.root)): sha256(locked)
        }
        (self.root / "config" / name).write_text(
            json.dumps(payload),
            encoding="utf-8",
        )

    def test_development_is_authorized_by_protocol_presence(self) -> None:
        self.assertTrue(authorization("development", self.root)["authorized"])

    def test_validation_fails_closed_without_development_freeze(self) -> None:
        result = authorization("validation", self.root)
        self.assertFalse(result["authorized"])
        self.assertIn("missing:frozen_after_development.json", result["reasons"])

    def test_confirmation_requires_both_locks(self) -> None:
        protocol_hash = sha256(self.protocol)
        self.write_freeze(
            "frozen_after_development.json",
            {
                "status": "locked_after_development",
                "protocol_sha256": protocol_hash,
                "development_result_sha256": "a",
                "candidate_catalog_sha256": "b",
                "validation_plan_sha256": "c",
            },
        )
        self.assertFalse(authorization("confirmation", self.root)["authorized"])
        self.write_freeze(
            "frozen_before_validation.json",
            {
                "status": "code_locked_before_validation",
                "protocol_sha256": protocol_hash,
                "development_lock_sha256": "g",
                "validation_plan_sha256": "h",
            },
        )
        self.write_freeze(
            "frozen_after_validation.json",
            {
                "status": "locked_after_validation",
                "protocol_sha256": protocol_hash,
                "validation_result_sha256": "d",
                "selected_representation_sha256": "e",
                "confirmation_analysis_sha256": "f",
            },
        )
        self.assertTrue(authorization("confirmation", self.root)["authorized"])

    def test_validation_requires_future_code_lock(self) -> None:
        protocol_hash = sha256(self.protocol)
        self.write_freeze(
            "frozen_after_development.json",
            {
                "status": "locked_after_development",
                "protocol_sha256": protocol_hash,
                "development_result_sha256": "a",
                "candidate_catalog_sha256": "b",
                "validation_plan_sha256": "c",
            },
        )
        result = authorization("validation", self.root)
        self.assertFalse(result["authorized"])
        self.assertIn("missing:frozen_before_validation.json", result["reasons"])

    def test_protocol_change_invalidates_lock(self) -> None:
        protocol_hash = sha256(self.protocol)
        self.write_freeze(
            "frozen_after_development.json",
            {
                "status": "locked_after_development",
                "protocol_sha256": protocol_hash,
                "development_result_sha256": "a",
                "candidate_catalog_sha256": "b",
                "validation_plan_sha256": "c",
            },
        )
        self.protocol.write_text('{"changed": true}\n', encoding="utf-8")
        result = authorization("validation", self.root)
        self.assertFalse(result["authorized"])
        self.assertIn(
            "protocol_mismatch:protocol_manifest.json",
            result["reasons"],
        )

    def test_locked_artifact_change_invalidates_next_stage(self) -> None:
        protocol_hash = sha256(self.protocol)
        self.write_freeze(
            "frozen_after_development.json",
            {
                "status": "locked_after_development",
                "protocol_sha256": protocol_hash,
                "development_result_sha256": "a",
                "candidate_catalog_sha256": "b",
                "validation_plan_sha256": "c",
            },
        )
        artifact = self.root / "results" / "frozen_after_development.json.artifact"
        artifact.write_text("changed\n", encoding="utf-8")
        result = authorization("validation", self.root)
        self.assertFalse(result["authorized"])
        self.assertIn(
            "locked_file_mismatch:results/frozen_after_development.json.artifact",
            result["reasons"],
        )


if __name__ == "__main__":
    unittest.main()
