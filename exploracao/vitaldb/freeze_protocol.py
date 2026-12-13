#!/usr/bin/env python3
"""Vincula protocolo, auditoria de metadados e gates antes dos sinais."""

from __future__ import annotations

import hashlib
import json
import platform
from pathlib import Path


ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def main() -> int:
    protocol_config = ROOT / "config" / "metadata_protocol.json"
    protocol = json.loads(protocol_config.read_text(encoding="utf-8"))
    metadata_result = ROOT / "results" / "metadata_audit.json"
    metadata = json.loads(metadata_result.read_text(encoding="utf-8"))
    if metadata.get("confirmation_track_values_accessed"):
        raise ValueError("a confirmação já foi acessada")
    original_manifest = ROOT / "results" / "protocol_manifest_original_64bit.json"
    intermediate_protocol = ROOT / "results" / "metadata_protocol_amended_16bit.json"
    intermediate_manifest = ROOT / "results" / "protocol_manifest_amended_16bit.json"
    intermediate_snapshot = ROOT / "results" / "protocol_snapshot_amended_16bit.json"
    pre_repair_manifest = ROOT / "results" / "protocol_manifest_pre_solver_repair.json"
    repair_deviation = ROOT / "results" / "solver_repair_deviation.json"
    first_repair_snapshot = ROOT / "results" / "solver_repair_attempt1_snapshot.json"
    development_summary = ROOT / "results" / "development_download_summary.json"
    development_manifest = ROOT / "private" / "development_download_manifest.json"
    amendment = protocol.get("amendment")
    software_repair = protocol.get("software_repair")
    amended = protocol.get("protocol_status") in {
        "amended_after_development_track_download_before_targets",
        "software_repaired_during_development_before_validation",
    }
    if amended:
        if not isinstance(amendment, dict):
            raise ValueError("emenda ausente no protocolo alterado")
        if sha256(original_manifest) != amendment["original_protocol_manifest_sha256"]:
            raise ValueError("manifesto original não coincide com a emenda")
        if sha256(development_manifest) != amendment["development_download_manifest_sha256"]:
            raise ValueError("download de desenvolvimento não coincide com a emenda")
        if sha256(intermediate_protocol) != amendment["intermediate_16bit_protocol_sha256"]:
            raise ValueError("protocolo intermediário não coincide com a emenda")
        if sha256(intermediate_manifest) != amendment["intermediate_16bit_manifest_sha256"]:
            raise ValueError("manifesto intermediário não coincide com a emenda")
        if sha256(intermediate_snapshot) != amendment["intermediate_16bit_snapshot_sha256"]:
            raise ValueError("auditoria de capacidade não coincide com a emenda")
    repaired = protocol.get("protocol_status") == (
        "software_repaired_during_development_before_validation"
    )
    if repaired:
        if not isinstance(software_repair, dict):
            raise ValueError("registro do reparo de software ausente")
        if sha256(pre_repair_manifest) != software_repair["pre_repair_manifest_sha256"]:
            raise ValueError("manifesto anterior ao reparo divergente")
        previous = json.loads(pre_repair_manifest.read_text(encoding="utf-8"))
        if (
            previous["files_sha256"]["pom_clinical_audit/src/pom_audit/finite_solver.py"]
            != software_repair["pre_repair_solver_sha256"]
        ):
            raise ValueError("hash do solucionador anterior divergente")
        if sha256(WORKSPACE / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver.py") != software_repair["repaired_solver_sha256"]:
            raise ValueError("hash do solucionador reparado divergente")
        if sha256(repair_deviation) != software_repair["deviation_record_sha256"]:
            raise ValueError("registro do desvio computacional divergente")
        if sha256(first_repair_snapshot) != software_repair["first_repair_snapshot_sha256"]:
            raise ValueError("snapshot do primeiro reparo divergente")
        first_snapshot = json.loads(first_repair_snapshot.read_text(encoding="utf-8"))
        if first_snapshot["protocol_manifest_sha256"] != software_repair["first_repair_manifest_sha256"]:
            raise ValueError("manifesto do primeiro reparo divergente")
    files = [
        WORKSPACE / "Protocolo_de_Validacao_Independente_VitalDB.md",
        protocol_config,
        Path(__file__),
        ROOT / "README.md",
        ROOT / "audit_metadata.py",
        ROOT / "download_stage.py",
        ROOT / "analysis_core.py",
        ROOT / "candidate_search.py",
        ROOT / "data_pipeline.py",
        ROOT / "run_development.py",
        ROOT / "lock_after_development.py",
        ROOT / "freeze_future_stages.py",
        ROOT / "stage_evaluator.py",
        ROOT / "run_validation.py",
        ROOT / "lock_after_validation.py",
        ROOT / "confirmation_statistics.py",
        ROOT / "confirmation_controls.py",
        ROOT / "predictive_models.py",
        ROOT / "run_confirmation.py",
        ROOT / "stage_gate.py",
        ROOT / "tests" / "test_analysis_core.py",
        ROOT / "tests" / "test_candidate_search.py",
        ROOT / "tests" / "test_data_pipeline.py",
        ROOT / "tests" / "test_run_development.py",
        ROOT / "tests" / "test_stage_evaluator.py",
        ROOT / "tests" / "test_confirmation_statistics.py",
        ROOT / "tests" / "test_confirmation_controls.py",
        ROOT / "tests" / "test_predictive_models.py",
        ROOT / "tests" / "test_stage_gate.py",
        metadata_result,
        ROOT / "results" / "metadata_manifest.json",
        WORKSPACE / "pom_clinical_audit" / "pyproject.toml",
        WORKSPACE / "pom_clinical_audit" / "src" / "pom_audit" / "finite_solver.py",
        WORKSPACE / "pom_clinical_audit" / "src" / "pom_audit" / "general_kernel.py",
        WORKSPACE / "pom_clinical_audit" / "src" / "pom_audit" / "minimax.py",
        WORKSPACE / "pom_clinical_audit" / "tests" / "test_general_kernel.py",
    ]
    if amended:
        files.extend([
            original_manifest,
            intermediate_protocol,
            intermediate_manifest,
            intermediate_snapshot,
            development_summary,
        ])
    if repaired:
        files.extend([pre_repair_manifest, repair_deviation, first_repair_snapshot])
    manifest = {
        "status": (
            "software_repaired_during_development_before_validation"
            if repaired
            else (
                "protocol_amended_after_development_track_download_before_targets"
                if amended
                else "protocol_frozen_before_track_values"
            )
        ),
        "protocol_frozen_date": "2026-12-11",
        "protocol_sha256": sha256(protocol_config),
        "targets_computed": repaired,
        "partial_development_candidate_results_discarded": repaired,
        "track_values_downloaded": amended,
        "development_track_values_accessed": amended,
        "confirmation_track_values_accessed": False,
        "files_sha256": {
            str(path.relative_to(WORKSPACE)): sha256(path) for path in files
        },
        "source_sha256": metadata["source_hashes"],
        "runtime": {
            "python": platform.python_version(),
            "implementation": platform.python_implementation(),
            "numpy": __import__("numpy").__version__,
            "scipy": __import__("scipy").__version__,
            "scikit_learn": __import__("sklearn").__version__,
        },
        "analysis_code_frozen": True,
    }
    if amended:
        manifest["original_protocol_manifest_sha256"] = sha256(original_manifest)
        manifest["development_download_manifest_sha256"] = sha256(
            development_manifest
        )
    if repaired:
        manifest["pre_repair_protocol_sha256"] = software_repair["pre_repair_protocol_sha256"]
        manifest["pre_repair_manifest_sha256"] = sha256(pre_repair_manifest)
        manifest["development_candidate_allocations_completed_before_repair"] = [9, 28]
    output = ROOT / "results" / "protocol_manifest.json"
    output.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
