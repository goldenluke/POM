#!/usr/bin/env python3
"""Executa o piloto público integral e produz resultados sem identificadores."""

from __future__ import annotations

import hashlib
import json
import platform
import sys
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
from pathlib import Path
from statistics import mean

import numpy
import scipy
import sklearn

PROJECT = Path(__file__).resolve().parent
WORKSPACE = PROJECT.parent
sys.path.insert(0, str(PROJECT / "src"))

from pom_audit.data import load_eicu_demo, load_mimic_demo
from pom_audit.design import disjoint_blocks, partition_records, within_site_blocks
from pom_audit.minimax import audit_block, full_profile, risk_block
from pom_audit.models import model_metrics, train_model_suite
from pom_audit.reporting import (
    contrast_from_audits,
    markdown_report,
    public_audit,
    summarize_audits,
    target_summary,
)
from pom_audit.representations import Channel, conventional_config
from pom_audit.search import run_searches
from pom_audit.statistics import bootstrap_mean, target_permutation_test


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def audits(blocks, config, channel):
    return [public_audit(audit_block(block, config, channel)) for block in blocks]


def risk_summary(blocks, config, channel):
    rows = [risk_block(block, config, channel)["risk"] for block in blocks]
    return {
        "blocks": len(rows),
        "mean_lower": mean(row["lower_float"] for row in rows) if rows else None,
        "mean_upper": mean(row["upper_float"] for row in rows) if rows else None,
        "exact_blocks": sum(row["gap"] == "0" for row in rows),
    }


def data_quality(records):
    measurements = 0
    exact_duplicates = 0
    same_time_extra_rows = 0
    maximum_bin_count = 0
    saturated_count_fields = 0
    affected_targets = 0
    changed_targets = 0
    maximum_target_change = F(0)
    deduplicated_would_be_ineligible = 0
    signed_target_change = F(0)
    for record in records:
        measurements += len(record.measurements)
        keys = [(value.second, value.value) for value in record.measurements]
        exact_duplicates += len(keys) - len(set(keys))
        time_counts = Counter(value.second for value in record.measurements)
        same_time_extra_rows += sum(count - 1 for count in time_counts.values() if count > 1)
        maximum_bin_count = max(maximum_bin_count, max(map(len, record.bins)))
        saturated_count_fields += sum(len(values) >= 255 for values in record.bins)
        seen = set()
        deduplicated = []
        for value in record.measurements:
            key = (value.second, value.value)
            if key not in seen:
                seen.add(key)
                deduplicated.append(value)
        if len(deduplicated) != len(record.measurements):
            affected_targets += 1
            target = F(sum(value.value < 65 for value in deduplicated), len(deduplicated))
            difference = target - record.target
            signed_target_change += difference
            changed_targets += int(difference != 0)
            maximum_target_change = max(maximum_target_change, abs(difference))
            bins = {value.second // (6 * 3600) for value in deduplicated}
            deduplicated_would_be_ineligible += int(len(deduplicated) < 8 or bins != {0, 1, 2, 3})
    return {
        "retained_measurement_rows": measurements,
        "exact_same_time_value_duplicates_retained": exact_duplicates,
        "same_time_extra_rows": same_time_extra_rows,
        "maximum_count_in_one_six_hour_bin": maximum_bin_count,
        "saturated_count_fields": saturated_count_fields,
        "patients_with_exact_duplicates": affected_targets,
        "patients_with_target_changed_under_exact_deduplication": changed_targets,
        "mean_signed_target_change_under_exact_deduplication": float(signed_target_change / len(records)),
        "maximum_absolute_target_change_under_exact_deduplication": float(maximum_target_change),
        "patients_ineligible_after_exact_deduplication": deduplicated_would_be_ineligible,
        "main_policy": "retain_source_rows; exact_deduplication_reported_as_sensitivity",
    }


def main() -> int:
    config_path = PROJECT / "configs" / "pilot_demo.json"
    config = json.loads(config_path.read_text(encoding="utf-8"))
    output = PROJECT / "results" / "public_demo_pilot"
    reports = PROJECT / "reports"
    output.mkdir(parents=True, exist_ok=True)
    reports.mkdir(parents=True, exist_ok=True)

    print("[1/9] Materializando coortes públicas", flush=True)
    mimic_root = WORKSPACE / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2"
    eicu_root = WORKSPACE / "eicu_demo" / "eicu-crd-demo-2.0.1"
    loader_options = {
        "minimum_measurements": config["minimum_measurements"],
        "plausible_min": config["plausible_map_min"],
        "plausible_max": config["plausible_map_max"],
    }
    mimic = load_mimic_demo(mimic_root, strict_availability=True, **loader_options)
    eicu = load_eicu_demo(eicu_root, **loader_options)

    print("[2/9] Congelando partições e blocos", flush=True)
    partitions = partition_records(mimic.records, config["seed_partition"])
    development_blocks = disjoint_blocks(
        partitions["train"] + partitions["validation"],
        config["block_size"],
        config["seed_blocks"],
    )
    internal_test_blocks = disjoint_blocks(
        partitions["test"], config["block_size"], config["seed_blocks"] + 1
    )
    external_blocks = within_site_blocks(
        eicu.records,
        config["block_size"],
        config["seed_blocks"] + 2,
        config["external_demo_maximum_blocks"],
    )
    if not development_blocks or not internal_test_blocks or not external_blocks:
        raise RuntimeError("número insuficiente de blocos para o piloto")

    print("[3/9] Executando G0–G8 no desenvolvimento", flush=True)
    channel = Channel.c1()
    search, selections = run_searches(
        partitions["train"],
        partitions["validation"],
        development_blocks,
        channel,
        config["seed_search"],
        config["search_budget"],
    )

    print("[4/9] Auditando teste interno e externo", flush=True)
    internal_group_risks = {
        group: risk_summary(internal_test_blocks, selected, channel)
        for group, selected in selections.items()
    }
    internal_g0 = audits(internal_test_blocks, selections["G0"], channel)
    internal_g5 = audits(internal_test_blocks, selections["G5"], channel)
    external_g0 = audits(external_blocks, selections["G0"], channel)
    external_g5 = audits(external_blocks, selections["G5"], channel)
    internal_contrast, internal_values = contrast_from_audits(internal_g0, internal_g5)
    external_contrast, external_values = contrast_from_audits(external_g0, external_g5)

    print("[5/9] Calculando perfil exaustivo e controles de canal", flush=True)
    profile_evaluation = risk_block(development_blocks[0], selections["G0"], channel)
    profile = full_profile(profile_evaluation)
    control_channels = (
        Channel.c0(),
        channel,
        Channel.nonempty_c1(),
        Channel.empty_only_control(),
        Channel.independent(F(1, 10)),
        Channel.independent(F(2, 5)),
    )
    controls = {
        candidate.identifier: {
            "internal": summarize_audits(audits(internal_test_blocks, selections["G0"], candidate)),
            "external_first_eight_blocks": summarize_audits(audits(external_blocks[:8], selections["G0"], candidate)),
        }
        for candidate in control_channels
    }

    print("[6/9] Treinando recuperadores e integrando o canal", flush=True)
    model_results = {}
    unique_representations = {}
    for group in ("G0", "G5", "G8"):
        unique_representations.setdefault(selections[group].identifier, (group, selections[group]))
    for _, (group, selected) in unique_representations.items():
        suite = train_model_suite(
            partitions["train"], partitions["validation"], selected, channel, config["seed_models"]
        )
        model_results[group] = {}
        for name, row in suite.items():
            model_results[group][name] = {
                "configuration": selected.identifier,
                "hyperparameters": row["hyperparameters"],
                "validation": row["validation"],
                "internal_test": model_metrics(row["model"], partitions["test"], selected, channel),
                "external_demo": model_metrics(row["model"], eicu.records, selected, channel),
            }

    print("[7/9] Executando bootstrap e permutação do alvo", flush=True)
    bootstrap = bootstrap_mean(
        external_values,
        config["seed_statistics"],
        config["bootstrap_repetitions"],
    )
    permutation = target_permutation_test(
        profile_evaluation["kernel"],
        profile_evaluation["targets"],
        config["seed_statistics"] + 1,
        config["permutation_repetitions"],
    )

    print("[8/9] Vinculando manifesto e resultados", flush=True)
    source_files = [
        mimic_root / "icu" / "chartevents.csv.gz",
        mimic_root / "icu" / "icustays.csv.gz",
        mimic_root / "hosp" / "patients.csv.gz",
        mimic_root / "icu" / "d_items.csv.gz",
        eicu_root / "patient.csv.gz",
        eicu_root / "vitalAperiodic.csv.gz",
    ]
    code_files = (
        sorted((PROJECT / "src").rglob("*.py"))
        + sorted((PROJECT / "tests").rglob("*.py"))
        + [Path(__file__), config_path, PROJECT / "README.md"]
    )
    results = {
        "study_status": {
            "analysis": "public_demo_pilot",
            "confirmatory": False,
            "clinical_validation": False,
            "credentialed_full_databases_used": False,
            "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        },
        "configuration": config,
        "cohorts": {
            "mimic_iv_demo": {
                "flow": mimic.flow,
                "contract": mimic.contract,
                "target": target_summary(mimic.records),
                "quality": data_quality(mimic.records),
            },
            "eicu_demo": {
                "flow": eicu.flow,
                "contract": eicu.contract,
                "target": target_summary(eicu.records),
                "quality": data_quality(eicu.records),
            },
        },
        "partitions": {
            "mimic": {name: len(records) for name, records in partitions.items()},
            "development_blocks": len(development_blocks),
            "internal_test_blocks": len(internal_test_blocks),
            "external_within_site_blocks_used": len(external_blocks),
            "unused_internal_test_patients": len(partitions["test"]) - len(internal_test_blocks) * config["block_size"],
        },
        "search": search,
        "audits": {
            "internal_test": {
                "all_groups_global_risk": internal_group_risks,
                "G0": {"summary": summarize_audits(internal_g0), "blocks": internal_g0},
                "G5": {"summary": summarize_audits(internal_g5), "blocks": internal_g5},
            },
            "external_demo": {
                "G0": {"summary": summarize_audits(external_g0), "blocks": external_g0},
                "G5": {"summary": summarize_audits(external_g5), "blocks": external_g5},
            },
            "channel_controls": controls,
        },
        "contrasts": {
            "internal_G0_minus_G5": internal_contrast,
            "external_G0_minus_G5": external_contrast,
        },
        "profile": profile,
        "models": model_results,
        "statistics": {
            "internal_contrast_bootstrap": bootstrap_mean(internal_values, config["seed_statistics"], config["bootstrap_repetitions"]),
            "external_contrast_bootstrap": bootstrap,
            "target_permutation": permutation,
        },
        "manifest": {
            "source_sha256": {str(path.relative_to(WORKSPACE)): sha256(path) for path in source_files},
            "code_sha256": {str(path.relative_to(PROJECT)): sha256(path) for path in code_files},
            "software": {
                "python": platform.python_version(),
                "numpy": numpy.__version__,
                "scipy": scipy.__version__,
                "scikit_learn": sklearn.__version__,
                "platform": platform.platform(),
            },
            "verification": "rational_bounds_recomputed_from_frozen_kernels",
            "identifiers_in_public_outputs": False,
        },
        "deviations_and_limits": [
            "public demos used instead of credentialed full databases",
            "eICU demo lacks an availability clock comparable to MIMIC storetime",
            "technical plausibility interval has not received independent clinical ratification",
            "external pilot capped at 32 disjoint within-site blocks for computation",
            "G4 and G5 did not receive wall-clock-matched search budgets in this integration pilot",
            "G2 used one fixed random-search repetition rather than a Monte Carlo distribution of searches",
            "no institutional or clinical validation claim",
        ],
    }
    result_path = output / "results.json"
    result_path.write_text(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")

    print("[9/9] Gerando relatório científico em português", flush=True)
    report_path = reports / "auditoria_minimax_bases_publicas.md"
    report_path.write_text(markdown_report(results), encoding="utf-8")
    manifest = {
        "results_sha256": sha256(result_path),
        "report_sha256": sha256(report_path),
        "config_sha256": sha256(config_path),
        **results["manifest"],
    }
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    print(f"RESULTS={result_path}")
    print(f"REPORT={report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
