#!/usr/bin/env python3
"""Verifica os certificados e congela catálogo e plano de validação."""

from __future__ import annotations

import json
from pathlib import Path

from data_pipeline import disjoint_blocks, load_stage_records, sha256
from run_development import CandidateEvaluator
from stage_gate import authorization


ROOT = Path(__file__).resolve().parent


def main() -> int:
    gate = authorization("development")
    if not gate["authorized"]:
        print(json.dumps(gate, indent=2, sort_keys=True, ensure_ascii=False))
        return 2
    result_path = ROOT / "results" / "development_result.json"
    catalog_path = ROOT / "results" / "development_candidate_catalog.json"
    if not result_path.is_file() or not catalog_path.is_file():
        raise FileNotFoundError("resultado ou catálogo de desenvolvimento ausente")
    result = json.loads(result_path.read_text(encoding="utf-8"))
    catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
    protocol_hash = gate["protocol_sha256"]
    if result.get("status") != "development_complete_exact":
        raise ValueError("desenvolvimento não possui status exato")
    if result.get("protocol_sha256") != protocol_hash or catalog.get("protocol_sha256") != protocol_hash:
        raise ValueError("resultado de desenvolvimento referencia outro protocolo")
    if result.get("candidate_catalog_sha256") != sha256(catalog_path):
        raise ValueError("hash do catálogo divergente no resultado")
    if not catalog.get("all_blocks_exactly_certified"):
        raise ValueError("catálogo contém blocos não certificados")
    if catalog.get("guided_evaluations") != 50 or catalog.get("random_evaluations") != 50:
        raise ValueError("orçamento de busca incompleto")

    config = json.loads((ROOT / "config" / "metadata_protocol.json").read_text(encoding="utf-8"))
    records, _ = load_stage_records("development")
    blocks, _ = disjoint_blocks(
        records,
        config["split"]["block_order_salt"],
        config["primary_comparison"]["confirmation_block_size"],
    )
    evaluator = CandidateEvaluator(blocks, protocol_hash)
    certificate_files: dict[str, str] = {}
    for entry in catalog["entries"]:
        allocation = tuple(entry["allocation"])
        verified = evaluator(allocation)
        if verified["certificate_bundle_sha256"] != entry["certificate_bundle_sha256"]:
            raise ValueError(f"hash de certificado divergente: {allocation}")
        path = evaluator.path(allocation)
        certificate_files[str(path.relative_to(ROOT))] = sha256(path)

    validation_plan_path = ROOT / "results" / "validation_plan.json"
    validation_plan = {
        "status": "validation_plan_frozen",
        "protocol_sha256": protocol_hash,
        "candidate_catalog_sha256": sha256(catalog_path),
        "candidate_generation_allowed": False,
        "evaluate_every_frozen_candidate": True,
        "guided_selection_rule": "minimum_validation_mean_risk_then_lexicographic_allocation_among_certificate_guided_candidates",
        "random_baseline_selection_rule": "minimum_validation_mean_risk_then_lexicographic_allocation_among_seeded_random_candidates",
        "uniform_allocation": [1, 1, 1, 1, 1, 1, 1, 1],
        "coverage_allocation": result["coverage_weighted_allocation"],
        "exact_certificate_required_for_every_block": True,
        "identifiers_emitted": False,
    }
    validation_plan_path.write_text(
        json.dumps(validation_plan, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    files = {
        str(result_path.relative_to(ROOT)): sha256(result_path),
        str(catalog_path.relative_to(ROOT)): sha256(catalog_path),
        str(validation_plan_path.relative_to(ROOT)): sha256(validation_plan_path),
        **certificate_files,
    }
    lock = {
        "status": "locked_after_development",
        "protocol_sha256": protocol_hash,
        "development_result_sha256": sha256(result_path),
        "candidate_catalog_sha256": sha256(catalog_path),
        "validation_plan_sha256": sha256(validation_plan_path),
        "files_sha256": dict(sorted(files.items())),
    }
    lock_path = ROOT / "config" / "frozen_after_development.json"
    lock_path.write_text(
        json.dumps(lock, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(lock, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
