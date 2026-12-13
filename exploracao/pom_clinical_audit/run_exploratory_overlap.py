#!/usr/bin/env python3
"""Seleciona um codec por geometria, congela-o e executa replicações externas."""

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

from pom_audit.data import load_challenge_2012_set
from pom_audit.design import disjoint_blocks
from pom_audit.exploratory_codecs import (
    CodecSpec,
    FlexibleChannel,
    aggregate_geometry,
    baseline_codec,
    build_kernel,
    codec_grid,
    geometry_metrics,
    geometry_rank_key,
)
from pom_audit.exploratory_reporting import markdown
from pom_audit.minimax import audit_prebuilt_kernel, full_profile
from pom_audit.reporting import (
    contrast_from_audits,
    public_audit,
    summarize_audits,
    target_summary,
)
from pom_audit.statistics import bootstrap_mean, target_permutation_test


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def directory_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    for file in sorted(path.glob("*.txt")):
        digest.update(file.name.encode("utf-8"))
        digest.update(bytes.fromhex(sha256(file)))
    return digest.hexdigest()


def audit_codec(block, spec, channel):
    kernel, alphabet = build_kernel(block, spec, channel)
    audit = audit_prebuilt_kernel(kernel, alphabet, [record.target for record in block])
    audit["codec"] = spec.identifier
    audit["channel"] = channel.identifier
    return audit


def public_audits(blocks, spec, channel):
    return [public_audit(audit_codec(block, spec, channel)) for block in blocks]


def main() -> int:
    config_path = PROJECT / "configs" / "exploratory_partial_overlap.json"
    config = json.loads(config_path.read_text(encoding="utf-8"))
    result_dir = PROJECT / "results" / "exploratory_partial_overlap"
    report_dir = PROJECT / "reports"
    result_dir.mkdir(parents=True, exist_ok=True)
    report_dir.mkdir(parents=True, exist_ok=True)
    frozen_path = PROJECT / "configs" / "frozen_partial_overlap_codec.json"

    print("[1/10] Carregando somente o conjunto A", flush=True)
    data_root = WORKSPACE / "physionet2012" / "data"
    cohort_a = load_challenge_2012_set(
        data_root / "set-a",
        config["minimum_measurements"],
        config["plausible_map_min"],
        config["plausible_map_max"],
    )
    records = list(cohort_a.records)
    random.Random(config["seed_partition"]).shuffle(records)
    geometry_count = config["geometry_blocks"] * config["block_size"]
    geometry_records = records[:geometry_count]
    risk_records = records[geometry_count:]
    geometry_blocks = disjoint_blocks(
        geometry_records,
        config["block_size"],
        config["seed_geometry_blocks"],
        config["geometry_blocks"],
    )
    risk_blocks = disjoint_blocks(
        risk_records,
        config["block_size"],
        config["seed_risk_blocks"],
        config["development_risk_blocks"],
    )

    print("[2/10] Avaliando a grade por geometria, sem alvos", flush=True)
    grid = codec_grid()
    primary = [
        spec for spec in grid
        if spec.bins == 4 and spec.interval_hours == 6 and spec.packet_order == "ordered"
    ]
    geometry_rows = []
    for spec in primary:
        aggregate = aggregate_geometry(
            [geometry_metrics(block, spec) for block in geometry_blocks]
        )
        geometry_rows.append((spec, aggregate))
    eligible = [
        (spec, row) for spec, row in geometry_rows
        if float(row["partial_mass_mean"]) > 0
        and float(row["deterministic_distinct_fraction"]) >= 0.25
        and int(row["payload_bits"]) <= 100
    ]
    if not eligible:
        raise RuntimeError("nenhum codec produz sobreposição parcial sob os critérios congelados")
    ranked = sorted(eligible, key=lambda item: geometry_rank_key(item[1]))
    selected_spec, selected_geometry = ranked[0]

    print("[3/10] Congelando o codec antes dos alvos e fontes externas", flush=True)
    frozen = {
        "status": "frozen_after_target_blind_geometry_selection",
        "freeze_sequence": "written_after_set_a_geometry_and_before_targets_or_external_sets",
        "selection_source": "challenge_2012_set_a_geometry_partition",
        "selection_uses_target": False,
        "semantic_constraints": config["primary_semantic_constraints"],
        "ranking": config["geometry_ranking"],
        "codec": selected_spec.json(),
        "selection_geometry": selected_geometry,
        "pre_freeze_config_sha256": sha256(config_path),
    }
    frozen_path.write_text(json.dumps(frozen, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    frozen_spec = CodecSpec.from_json(json.loads(frozen_path.read_text(encoding="utf-8"))["codec"])

    print("[4/10] Calculando riscos no desenvolvimento pós-congelamento", flush=True)
    baseline = baseline_codec()
    channel = FlexibleChannel.independent()
    development_baseline = public_audits(risk_blocks, baseline, channel)
    development_selected_raw = [audit_codec(block, frozen_spec, channel) for block in risk_blocks]
    development_selected = [public_audit(row) for row in development_selected_raw]

    print("[5/10] Carregando B e C somente após o congelamento", flush=True)
    cohort_b = load_challenge_2012_set(
        data_root / "set-b",
        config["minimum_measurements"],
        config["plausible_map_min"],
        config["plausible_map_max"],
    )
    cohort_c = load_challenge_2012_set(
        data_root / "set-c",
        config["minimum_measurements"],
        config["plausible_map_min"],
        config["plausible_map_max"],
    )
    blocks_b = disjoint_blocks(
        cohort_b.records, config["block_size"], config["seed_external_b"], config["external_blocks_per_source"]
    )
    blocks_c = disjoint_blocks(
        cohort_c.records, config["block_size"], config["seed_external_c"], config["external_blocks_per_source"]
    )

    print("[6/10] Executando as replicações externas congeladas", flush=True)
    external_b_baseline = public_audits(blocks_b, baseline, channel)
    external_b_selected = public_audits(blocks_b, frozen_spec, channel)
    external_c_baseline = public_audits(blocks_c, baseline, channel)
    external_c_selected = public_audits(blocks_c, frozen_spec, channel)

    print("[7/10] Calculando perfil e controles de mecanismo", flush=True)
    profiles = [
        full_profile(development_selected_raw[index]["_raw"])
        for index in range(min(config["profile_blocks"], len(development_selected_raw)))
    ]
    control_sources = {
        "development": risk_blocks[: config["control_blocks_per_source"]],
        "external_b": blocks_b[: config["control_blocks_per_source"]],
        "external_c": blocks_c[: config["control_blocks_per_source"]],
    }
    controls = {}
    empty_mass = F(1, 4) ** frozen_spec.bins
    control_channels = (
        FlexibleChannel.deterministic(),
        channel,
        FlexibleChannel.conditioned_nonempty(),
        FlexibleChannel.empty_only(empty_mass),
    )
    for scope, blocks in control_sources.items():
        controls[scope] = {
            candidate.identifier: summarize_audits(public_audits(blocks, frozen_spec, candidate))
            for candidate in control_channels
        }

    print("[8/10] Executando inferência descritiva e permutação", flush=True)
    audits_by_scope = {
        "development": (development_baseline, development_selected),
        "external_b": (external_b_baseline, external_b_selected),
        "external_c": (external_c_baseline, external_c_selected),
    }
    contrasts = {}
    statistics = {}
    for offset, (scope, (left, right)) in enumerate(audits_by_scope.items()):
        contrast, values = contrast_from_audits(left, right)
        contrasts[scope] = contrast
        delta_values = [row["delta_lower_float"] for row in right]
        statistics[f"{scope}_risk_contrast_bootstrap"] = bootstrap_mean(
            values, config["seed_statistics"] + offset, config["bootstrap_repetitions"]
        )
        statistics[f"{scope}_collective_delta_bootstrap"] = bootstrap_mean(
            delta_values, config["seed_statistics"] + 10 + offset, config["bootstrap_repetitions"]
        )
    first = development_selected_raw[0]["_raw"]
    statistics["target_permutation"] = target_permutation_test(
        first["kernel"], first["targets"], config["seed_statistics"] + 100, config["permutation_repetitions"]
    )

    print("[9/10] Gerando resultados e relatório", flush=True)
    audits = {
        scope: {
            "baseline": {"summary": summarize_audits(left), "blocks": left},
            "selected": {"summary": summarize_audits(right), "blocks": right},
        }
        for scope, (left, right) in audits_by_scope.items()
    }
    results = {
        "study_status": {
            "analysis": config["analysis_label"],
            "confirmatory": False,
            "selection_uses_target": False,
            "external_loaded_after_freeze": True,
            "clinical_validation": False,
            "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        },
        "configuration": config,
        "cohorts": {
            "set_a": {"flow": cohort_a.flow, "contract": cohort_a.contract, "target": target_summary(cohort_a.records)},
            "set_b": {"flow": cohort_b.flow, "contract": cohort_b.contract, "target": target_summary(cohort_b.records)},
            "set_c": {"flow": cohort_c.flow, "contract": cohort_c.contract, "target": target_summary(cohort_c.records)},
        },
        "partitions": {
            "geometry_records": len(geometry_records),
            "development_risk_records_available": len(risk_records),
            "geometry_blocks": len(geometry_blocks),
            "development_risk_blocks": len(risk_blocks),
            "external_b_blocks": len(blocks_b),
            "external_c_blocks": len(blocks_c),
        },
        "grid": {
            "total_codecs": len(grid),
            "primary_candidates": len(primary),
            "geometry_eligible": len(eligible),
            "top_geometry": [row for _, row in ranked[:10]],
        },
        "frozen_codec": frozen,
        "audits": audits,
        "profiles": profiles,
        "controls": controls,
        "contrasts": contrasts,
        "statistics": statistics,
        "deviations_and_limits": [
            "exploratory study on locally available challenge data",
            "record is the identity unit; longitudinal patient deduplication unavailable",
            "availability clock unavailable",
            "packet-loss channel is controlled rather than empirically estimated",
            "selected codec has fewer informative bits than baseline",
            "no trained clinical model in this identification stage",
        ],
    }
    result_path = result_dir / "results.json"
    result_path.write_text(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    report_path = report_dir / "estudo_exploratorio_sobreposicoes_parciais.md"
    report_path.write_text(markdown(results), encoding="utf-8")

    print("[10/10] Vinculando manifesto", flush=True)
    code_files = (
        sorted((PROJECT / "src").rglob("*.py"))
        + sorted((PROJECT / "tests").rglob("*.py"))
        + [Path(__file__), config_path, frozen_path, PROJECT / "README.md"]
    )
    manifest = {
        "results_sha256": sha256(result_path),
        "report_sha256": sha256(report_path),
        "config_sha256": sha256(config_path),
        "frozen_codec_sha256": sha256(frozen_path),
        "source_directory_sha256": {
            name: directory_sha256(data_root / name) for name in ("set-a", "set-b", "set-c")
        },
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
    manifest_path = result_dir / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False), encoding="utf-8")
    print(f"FROZEN={frozen_path}")
    print(f"RESULTS={result_path}")
    print(f"REPORT={report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
