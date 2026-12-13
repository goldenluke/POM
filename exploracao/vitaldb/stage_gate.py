#!/usr/bin/env python3
"""Gate fail-closed para impedir acesso precoce às partições VitalDB."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _locked_file(
    path: Path,
    expected_status: str,
    protocol_sha256: str,
    required: tuple[str, ...],
) -> tuple[bool, list[str], dict[str, Any] | None]:
    reasons: list[str] = []
    if not path.is_file():
        return False, [f"missing:{path.name}"], None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False, [f"invalid_json:{path.name}"], None
    if payload.get("status") != expected_status:
        reasons.append(f"wrong_status:{path.name}")
    if payload.get("protocol_sha256") != protocol_sha256:
        reasons.append(f"protocol_mismatch:{path.name}")
    for key in required:
        if not payload.get(key):
            reasons.append(f"missing_field:{path.name}:{key}")
    frozen_files = payload.get("files_sha256")
    if not isinstance(frozen_files, dict) or not frozen_files:
        reasons.append(f"missing_field:{path.name}:files_sha256")
    else:
        root = path.parent.parent
        for relative, expected_hash in frozen_files.items():
            frozen = root / relative
            if not frozen.is_file():
                reasons.append(f"missing_locked_file:{relative}")
            elif sha256(frozen) != expected_hash:
                reasons.append(f"locked_file_mismatch:{relative}")
    return not reasons, reasons, payload


def authorization(stage: str, root: Path = ROOT) -> dict[str, Any]:
    if stage not in {"development", "validation", "confirmation"}:
        raise ValueError("estágio desconhecido")
    protocol_path = root / "config" / "metadata_protocol.json"
    if not protocol_path.is_file():
        return {
            "stage": stage,
            "authorized": False,
            "reasons": ["missing:metadata_protocol.json"],
        }
    protocol_hash = sha256(protocol_path)
    manifest_path = root / "results" / "protocol_manifest.json"
    if not manifest_path.is_file():
        return {
            "stage": stage,
            "authorized": False,
            "reasons": ["missing:protocol_manifest.json"],
            "protocol_sha256": protocol_hash,
        }
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {
            "stage": stage,
            "authorized": False,
            "reasons": ["invalid_json:protocol_manifest.json"],
            "protocol_sha256": protocol_hash,
        }
    manifest_reasons: list[str] = []
    protocol = json.loads(protocol_path.read_text(encoding="utf-8"))
    protocol_status = protocol.get("protocol_status")
    if protocol_status == "software_repaired_during_development_before_validation":
        expected_manifest_status = protocol_status
    elif protocol_status == "amended_after_development_track_download_before_targets":
        expected_manifest_status = "protocol_amended_after_development_track_download_before_targets"
    else:
        expected_manifest_status = "protocol_frozen_before_track_values"
    if manifest.get("status") != expected_manifest_status:
        manifest_reasons.append("wrong_status:protocol_manifest.json")
    if manifest.get("protocol_sha256") != protocol_hash:
        manifest_reasons.append("protocol_mismatch:protocol_manifest.json")
    frozen_files = manifest.get("files_sha256")
    if not isinstance(frozen_files, dict):
        manifest_reasons.append("missing_field:protocol_manifest.json:files_sha256")
    else:
        workspace = root.parent
        for relative, expected_hash in frozen_files.items():
            path = workspace / relative
            if not path.is_file():
                manifest_reasons.append(f"missing_frozen_file:{relative}")
            elif sha256(path) != expected_hash:
                manifest_reasons.append(f"frozen_file_mismatch:{relative}")
    if manifest_reasons:
        return {
            "stage": stage,
            "authorized": False,
            "reasons": manifest_reasons,
            "protocol_sha256": protocol_hash,
        }
    if stage == "development":
        return {
            "stage": stage,
            "authorized": True,
            "reasons": [],
            "protocol_sha256": protocol_hash,
        }
    development_ok, development_reasons, _ = _locked_file(
        root / "config" / "frozen_after_development.json",
        "locked_after_development",
        protocol_hash,
        (
            "development_result_sha256",
            "candidate_catalog_sha256",
            "validation_plan_sha256",
        ),
    )
    future_code_ok, future_code_reasons, _ = _locked_file(
        root / "config" / "frozen_before_validation.json",
        "code_locked_before_validation",
        protocol_hash,
        (
            "development_lock_sha256",
            "validation_plan_sha256",
        ),
    )
    if stage == "validation":
        return {
            "stage": stage,
            "authorized": development_ok and future_code_ok,
            "reasons": development_reasons + future_code_reasons,
            "protocol_sha256": protocol_hash,
        }
    validation_ok, validation_reasons, _ = _locked_file(
        root / "config" / "frozen_after_validation.json",
        "locked_after_validation",
        protocol_hash,
        (
            "validation_result_sha256",
            "selected_representation_sha256",
            "confirmation_analysis_sha256",
        ),
    )
    reasons = development_reasons + future_code_reasons + validation_reasons
    return {
        "stage": stage,
        "authorized": development_ok and future_code_ok and validation_ok,
        "reasons": reasons,
        "protocol_sha256": protocol_hash,
    }


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser()
    command.add_argument(
        "stage",
        choices=("development", "validation", "confirmation"),
    )
    return command


def main() -> int:
    args = parser().parse_args()
    result = authorization(args.stage)
    print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    return 0 if result["authorized"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
