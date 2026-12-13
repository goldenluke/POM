#!/usr/bin/env python3
"""Audita a ponte entre artefatos empíricos congelados e replays Lean."""

from __future__ import annotations

import hashlib
import json
import statistics
from fractions import Fraction
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent.parent
AVAILABILITY = (
    ROOT
    / "pom_clinical_audit"
    / "results"
    / "empirical_availability_calibration"
    / "results.json"
)
BENCHMARK = ROOT / "witness_optimization" / "results" / "external_benchmark.json"
CERTIFICATE = (
    ROOT
    / "pom_clinical_audit"
    / "results"
    / "general_kernel_theory_demo"
    / "certificate.json"
)
EMPIRICAL_REPLAY = (
    ROOT / "teoria" / "lean" / "PerfisMinimax" / "EmpiricalReplay.lean"
)
CERTIFICATE_REPLAY = (
    ROOT / "teoria" / "lean" / "PerfisMinimax" / "CertificateReplay.lean"
)
OUTPUT = ROOT / "witness_optimization" / "results" / "formal_empirical_bridge.json"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction(value: Any) -> Fraction:
    return Fraction(str(value))


def distribution(payload: dict[str, Any]) -> dict[str, Fraction]:
    return {
        key: fraction(value["mass"] if isinstance(value, dict) else value)
        for key, value in payload.items()
    }


def main() -> int:
    availability = json.loads(AVAILABILITY.read_text(encoding="utf-8"))
    benchmark = json.loads(BENCHMARK.read_text(encoding="utf-8"))
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))

    channel_distributions = {
        "primary": distribution(
            availability["channels"]["primary"]["distribution"]
        ),
        "conditioned_nonempty": distribution(
            availability["channels"]["conditioned_nonempty"]
        ),
        "independent_marginals": distribution(
            availability["channels"]["independent_marginals"]
        ),
    }
    for name, masses in channel_distributions.items():
        if not masses or any(value < 0 for value in masses.values()):
            raise AssertionError(f"distribuição inválida: {name}")
        if sum(masses.values(), Fraction()) != 1:
            raise AssertionError(f"distribuição não normalizada: {name}")

    calibration_records = int(
        availability["channels"]["primary"]["calibration_summary"]["records"]
    )
    counts = {
        mask: mass * calibration_records
        for mask, mass in channel_distributions["primary"].items()
    }
    if any(value.denominator != 1 for value in counts.values()):
        raise AssertionError("massas primárias não correspondem a contagens inteiras")
    if sum(int(value) for value in counts.values()) != calibration_records:
        raise AssertionError("contagens primárias não fecham")
    if availability["contract"]["channel_uses_target"] is not False:
        raise AssertionError("estimador do canal consulta o alvo")
    if availability["partitions"]["patient_disjoint"] is not True:
        raise AssertionError("partições de calibração e avaliação se sobrepõem")

    block_count = 0
    positive_collective_blocks = 0
    exact_global_blocks = 0
    for audit in availability["audits"].values():
        for block in audit["blocks"]:
            block_count += 1
            lower = fraction(block["global"]["lower"])
            upper = fraction(block["global"]["upper"])
            pair_lower = fraction(block["pairwise_lower"])
            pair_upper = fraction(block["pairwise_upper"])
            delta_lower = fraction(block["delta_lower"])
            delta_upper = fraction(block["delta_upper"])
            if not (lower <= upper and pair_lower <= pair_upper):
                raise AssertionError("intervalo bilateral invertido")
            if delta_lower != lower - pair_upper:
                raise AssertionError("delta inferior inconsistente")
            if delta_upper != upper - pair_lower:
                raise AssertionError("delta superior inconsistente")
            if block["global"]["optimal"] and lower != upper:
                raise AssertionError("bloco ótimo com gap positivo")
            exact_global_blocks += int(lower == upper)
            positive_collective_blocks += int(delta_lower > 0)

    timing_datasets = 0
    timing_observations = 0
    for dataset in benchmark["datasets"]:
        baseline = [int(value) for value in dataset["baseline_timing_ns"]]
        screening = [int(value) for value in dataset["screening_timing_ns"]]
        if len(baseline) != 3 or len(screening) != 3:
            raise AssertionError("número inesperado de repetições")
        if any(value <= 0 for value in baseline + screening):
            raise AssertionError("tempo não positivo")
        if int(statistics.median(baseline)) != int(dataset["baseline_median_ns"]):
            raise AssertionError("mediana basal inconsistente")
        if int(statistics.median(screening)) != int(dataset["screening_median_ns"]):
            raise AssertionError("mediana de triagem inconsistente")
        if dataset["best_upper_preserved"] is not True:
            raise AssertionError("benchmark não preservou a melhor cota")
        timing_datasets += 1
        timing_observations += len(baseline) + len(screening)

    if certificate["global"]["gap"] != "0":
        raise AssertionError("certificado publicado não é exato")
    hashes = {
        "availability": sha256(AVAILABILITY),
        "benchmark": sha256(BENCHMARK),
        "certificate": sha256(CERTIFICATE),
    }
    empirical_text = EMPIRICAL_REPLAY.read_text(encoding="utf-8")
    certificate_text = CERTIFICATE_REPLAY.read_text(encoding="utf-8")
    if hashes["availability"] not in empirical_text:
        raise AssertionError("hash de disponibilidade ausente do replay Lean")
    if hashes["benchmark"] not in empirical_text:
        raise AssertionError("hash de benchmark ausente do replay Lean")
    if hashes["certificate"] not in certificate_text:
        raise AssertionError("hash do certificado ausente do replay Lean")

    report = {
        "status": "formal_empirical_bridge_passed",
        "source_hashes": hashes,
        "replay_hashes": {
            "empirical": sha256(EMPIRICAL_REPLAY),
            "certificate": sha256(CERTIFICATE_REPLAY),
        },
        "channel_distributions_normalized": sorted(channel_distributions),
        "calibration_records": calibration_records,
        "calibration_counts": {
            key: int(value) for key, value in sorted(counts.items())
        },
        "patient_disjoint": True,
        "channel_uses_target": False,
        "empirical_blocks_checked": block_count,
        "exact_global_blocks": exact_global_blocks,
        "positive_collective_blocks": positive_collective_blocks,
        "timing_datasets": timing_datasets,
        "raw_timing_observations": timing_observations,
        "scope": {
            "lean": (
                "normalização por contagens, pushforward estocástico, "
                "certificado minimax publicado, excesso coletivo racional "
                "e medianas dos tempos congelados"
            ),
            "external": (
                "extração dos registros, funcionamento do relógio, identidade "
                "da coorte e hashes dos artefatos"
            ),
        },
    }
    OUTPUT.write_text(
        json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(OUTPUT)
    print(json.dumps(report, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
