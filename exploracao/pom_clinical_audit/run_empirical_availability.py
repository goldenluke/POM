#!/usr/bin/env python3
"""Calibra um canal conjunto por ``storetime`` e audita-o sem retuning."""

from __future__ import annotations

import hashlib
import json
import platform
import random
import sys
from datetime import datetime, timezone
from fractions import Fraction as F
from pathlib import Path

import numpy
import scipy
import sklearn

PROJECT = Path(__file__).resolve().parent
WORKSPACE = PROJECT.parent
sys.path.insert(0, str(PROJECT / "src"))

from pom_audit.availability_reporting import markdown
from pom_audit.confirmatory import assess_confirmatory_readiness
from pom_audit.design import disjoint_blocks
from pom_audit.empirical_availability import (
    availability_summary,
    build_kernel_from_masks,
    condition_nonempty,
    empirical_mask_distribution,
    independent_mask_distribution,
    load_mimic_availability,
    mask_distribution_json,
    mask_total_variation,
)
from pom_audit.exploratory_codecs import CodecSpec
from pom_audit.minimax import audit_prebuilt_kernel, full_profile
from pom_audit.reporting import public_audit, summarize_audits, target_summary
from pom_audit.star_bridge import audit_star_bridge
from pom_audit.statistics import target_permutation_test


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def audit_blocks(blocks, spec, masks, label):
    raw = []
    public = []
    for block in blocks:
        kernel, alphabet = build_kernel_from_masks(block, spec, masks)
        audit = audit_prebuilt_kernel(kernel, alphabet, [record.target for record in block])
        audit["codec"] = spec.identifier
        audit["channel"] = label
        raw.append(audit)
        public.append(public_audit(audit))
    return raw, public


def main() -> int:
    config_path = PROJECT / "configs" / "empirical_availability_calibration.json"
    confirmatory_path = PROJECT / "configs" / "confirmatory_protocol.json"
    codec_path = PROJECT / "configs" / "frozen_partial_overlap_codec.json"
    frozen_channel_path = PROJECT / "configs" / "frozen_empirical_availability_channel.json"
    config = json.loads(config_path.read_text(encoding="utf-8"))
    confirmatory_protocol = json.loads(confirmatory_path.read_text(encoding="utf-8"))
    codec_payload = json.loads(codec_path.read_text(encoding="utf-8"))
    spec = CodecSpec.from_json(codec_payload["codec"])
    output = PROJECT / "results" / "empirical_availability_calibration"
    reports = PROJECT / "reports"
    output.mkdir(parents=True, exist_ok=True)
    reports.mkdir(parents=True, exist_ok=True)

    print("[1/9] Carregando aquisição e armazenamento sem consultar alvos", flush=True)
    mimic_root = WORKSPACE / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2"
    cohort = load_mimic_availability(
        mimic_root,
        minimum_measurements=config["minimum_measurements"],
        plausible_min=config["plausible_map_min"],
        plausible_max=config["plausible_map_max"],
    )
    values = list(cohort.records)
    random.Random(config["seed_partition"]).shuffle(values)
    calibration = tuple(values[: config["calibration_records"]])
    evaluation = tuple(values[config["calibration_records"] :])
    if len(calibration) != config["calibration_records"]:
        raise RuntimeError("registros insuficientes para a calibração congelada")

    print("[2/9] Estimando e congelando a distribuição conjunta de máscaras", flush=True)
    primary_grace = config["primary_grace_minutes"]
    primary_masks = empirical_mask_distribution(calibration, primary_grace)
    frozen_channel = {
        "status": "frozen_after_target_blind_availability_calibration",
        "freeze_sequence": "codec_then_patient_partition_then_joint_masks_then_evaluation_targets",
        "source": config["source"],
        "source_already_consulted": True,
        "confirmatory": False,
        "seed_partition": config["seed_partition"],
        "calibration_records": len(calibration),
        "grace_minutes": primary_grace,
        "packet_rule": config["packet_rule"],
        "estimator": config["channel_estimator"],
        "selection_uses_target": False,
        "codec": spec.json(),
        "codec_sha256": sha256(codec_path),
        "config_sha256": sha256(config_path),
        "mask_distribution": mask_distribution_json(primary_masks, spec.bins),
    }
    frozen_channel_path.write_text(
        json.dumps(frozen_channel, indent=2, sort_keys=True, ensure_ascii=False),
        encoding="utf-8",
    )

    print("[3/9] Formando blocos de avaliação após o congelamento", flush=True)
    evaluation_records = tuple(item.record for item in evaluation)
    blocks = disjoint_blocks(
        evaluation_records,
        config["evaluation_block_size"],
        config["seed_blocks"],
        config["evaluation_blocks"],
    )
    if len(blocks) != config["evaluation_blocks"]:
        raise RuntimeError("avaliação não contém o número congelado de blocos")

    print("[4/9] Auditando canal conjunto e controles", flush=True)
    independent_masks = independent_mask_distribution(primary_masks, spec.bins)
    nonempty_masks = condition_nonempty(primary_masks)
    full_masks = {(1 << spec.bins) - 1: F(1)}
    channel_definitions = {
        "empirical_joint": primary_masks,
        "independent_marginals": independent_masks,
        "empirical_conditioned_nonempty": nonempty_masks,
        "deterministic_full": full_masks,
    }
    raw_audits = {}
    audits = {}
    for label, masks in channel_definitions.items():
        raw, public = audit_blocks(blocks, spec, masks, label)
        raw_audits[label] = raw
        audits[label] = {"summary": summarize_audits(public), "blocks": public}

    print("[5/9] Calculando perfil exato e ponte para estrelas", flush=True)
    first = raw_audits["empirical_joint"][0]["_raw"]
    profile = full_profile(first)
    bridge = audit_star_bridge(first["kernel"], first["targets"])
    bridge.pop("_projected_kernel", None)

    print("[6/9] Executando sensibilidades temporais", flush=True)
    sensitivity = []
    for grace in config["sensitivity_grace_minutes"]:
        calibration_masks = empirical_mask_distribution(calibration, grace)
        evaluation_masks = empirical_mask_distribution(evaluation, grace)
        _, public = audit_blocks(blocks, spec, calibration_masks, f"empirical_joint_grace_{grace}")
        sensitivity.append(
            {
                "grace_minutes": grace,
                "calibration_summary": availability_summary(calibration, grace),
                "evaluation_summary": availability_summary(evaluation, grace),
                "calibration_evaluation_tv": float(mask_total_variation(calibration_masks, evaluation_masks)),
                "audit_summary": summarize_audits(public),
            }
        )

    print("[7/9] Executando permutação diagnóstica", flush=True)
    permutation = target_permutation_test(
        first["kernel"],
        first["targets"],
        config["seed_permutation"],
        config["permutation_repetitions"],
    )

    print("[8/9] Gerando resultados e artigo", flush=True)
    evaluation_primary_masks = empirical_mask_distribution(evaluation, primary_grace)
    results = {
        "study_status": {
            "analysis": config["analysis_label"],
            "confirmatory": False,
            "clinical_validation": False,
            "source_already_consulted": True,
            "channel_selection_uses_target": False,
            "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        },
        "configuration": config,
        "cohort": cohort.flow,
        "contract": cohort.contract,
        "partitions": {
            "calibration_records": len(calibration),
            "evaluation_records": len(evaluation_records),
            "evaluation_blocks": len(blocks),
            "unused_evaluation_records": len(evaluation_records) - len(blocks) * config["evaluation_block_size"],
            "patient_disjoint": not (
                {item.record.patient_id for item in calibration}
                & {item.record.patient_id for item in evaluation}
            ),
        },
        "targets": target_summary(evaluation_records),
        "availability": {
            "all_records": availability_summary(cohort.records, primary_grace),
            "calibration": availability_summary(calibration, primary_grace),
            "evaluation": availability_summary(evaluation, primary_grace),
        },
        "channels": {
            "primary": {
                "distribution": mask_distribution_json(primary_masks, spec.bins),
                "calibration_summary": availability_summary(calibration, primary_grace),
                "evaluation_summary": availability_summary(evaluation, primary_grace),
                "calibration_evaluation_tv": float(mask_total_variation(primary_masks, evaluation_primary_masks)),
                "joint_independent_tv": float(mask_total_variation(primary_masks, independent_masks)),
            },
            "independent_marginals": mask_distribution_json(independent_masks, spec.bins),
            "conditioned_nonempty": mask_distribution_json(nonempty_masks, spec.bins),
        },
        "audits": audits,
        "profile": profile,
        "star_bridge": bridge,
        "target_permutation": permutation,
        "sensitivity": sensitivity,
        "confirmatory_readiness": assess_confirmatory_readiness(confirmatory_protocol, None),
        "deviations_and_limits": [
            "calibration source is a small public demo already consulted",
            "storetime is a persistence proxy rather than proven clinical visibility",
            "only three patient-disjoint evaluation blocks are available",
            "joint mask channel is marginal and not conditioned on patient state",
            "star projection is constructive rather than globally optimal",
        ],
    }
    result_path = output / "results.json"
    report_path = reports / "calibracao_canal_empirico_disponibilidade.md"
    result_path.write_text(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    report_path.write_text(markdown(results), encoding="utf-8")

    print("[9/9] Vinculando manifesto", flush=True)
    source_files = (
        mimic_root / "icu" / "chartevents.csv.gz",
        mimic_root / "icu" / "icustays.csv.gz",
        mimic_root / "hosp" / "patients.csv.gz",
    )
    code_files = (
        sorted((PROJECT / "src").rglob("*.py"))
        + sorted((PROJECT / "tests").rglob("*.py"))
        + [
            Path(__file__),
            config_path,
            confirmatory_path,
            codec_path,
            frozen_channel_path,
            PROJECT / "README.md",
        ]
    )
    manifest = {
        "results_sha256": sha256(result_path),
        "report_sha256": sha256(report_path),
        "configuration_sha256": sha256(config_path),
        "confirmatory_protocol_sha256": sha256(confirmatory_path),
        "codec_sha256": sha256(codec_path),
        "frozen_channel_sha256": sha256(frozen_channel_path),
        "source_sha256": {str(path.relative_to(WORKSPACE)): sha256(path) for path in source_files},
        "code_sha256": {str(path.relative_to(PROJECT)): sha256(path) for path in code_files},
        "software": {
            "python": platform.python_version(),
            "numpy": numpy.__version__,
            "scipy": scipy.__version__,
            "scikit_learn": sklearn.__version__,
            "platform": platform.platform(),
        },
        "identifiers_in_public_outputs": False,
    }
    manifest_path = output / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    print(f"FROZEN_CHANNEL={frozen_channel_path}")
    print(f"RESULTS={result_path}")
    print(f"REPORT={report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
