#!/usr/bin/env python3
"""Gera replay Lean dos estimadores, efeitos e tempos empíricos congelados."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
AVAILABILITY = (
    ROOT
    / "pom_clinical_audit"
    / "results"
    / "empirical_availability_calibration"
    / "results.json"
)
BENCHMARK = ROOT / "witness_optimization" / "results" / "external_benchmark.json"
OUTPUT = (
    ROOT
    / "teoria"
    / "lean"
    / "PerfisMinimax"
    / "EmpiricalReplay.lean"
)


def natural_vector(values: list[int]) -> str:
    return "![" + ", ".join(str(int(value)) for value in values) + "]"


def rational(value: object) -> str:
    fraction = Fraction(str(value))
    if fraction.denominator == 1:
        return f"({fraction.numerator} : ℚ)"
    return f"(({fraction.numerator} : ℚ) / ({fraction.denominator} : ℚ))"


def main() -> int:
    availability = json.loads(AVAILABILITY.read_text(encoding="utf-8"))
    benchmark = json.loads(BENCHMARK.read_text(encoding="utf-8"))
    distribution = availability["channels"]["primary"]["distribution"]
    calibration_records = int(
        availability["channels"]["primary"]["calibration_summary"]["records"]
    )
    counts = [
        int(Fraction(entry["mass"]) * calibration_records)
        for _, entry in sorted(distribution.items())
    ]
    if sum(counts) != calibration_records:
        raise ArithmeticError("contagens empíricas não fecham")
    positive_block = next(
        block
        for block in availability["audits"]["empirical_joint"]["blocks"]
        if Fraction(block["delta_lower"]) > 0
    )
    timing_rows: list[tuple[str, list[int], int, list[int], int]] = []
    for dataset in benchmark["datasets"]:
        baseline = [int(value) for value in dataset["baseline_timing_ns"]]
        screening = [int(value) for value in dataset["screening_timing_ns"]]
        if len(baseline) != 3 or len(screening) != 3:
            raise ValueError("o replay exige três repetições")
        timing_rows.append(
            (
                str(dataset["name"]),
                baseline,
                int(dataset["baseline_median_ns"]),
                screening,
                int(dataset["screening_median_ns"]),
            )
        )
    source_hashes = {
        "availability": hashlib.sha256(AVAILABILITY.read_bytes()).hexdigest(),
        "benchmark": hashlib.sha256(BENCHMARK.read_bytes()).hexdigest(),
    }
    timing_defs: list[str] = []
    timing_checks: list[str] = []
    for index, (name, baseline, baseline_median, screening, screening_median) in enumerate(
        timing_rows
    ):
        timing_defs.extend(
            [
                f"def baselineTiming{index} : Fin 3 → ℕ := {natural_vector(baseline)}",
                f"def screeningTiming{index} : Fin 3 → ℕ := {natural_vector(screening)}",
            ]
        )
        timing_checks.append(
            f"""theorem timingReplay{index} :
    medianThree (baselineTiming{index} 0) (baselineTiming{index} 1)
        (baselineTiming{index} 2) = {baseline_median} ∧
      medianThree (screeningTiming{index} 0) (screeningTiming{index} 1)
        (screeningTiming{index} 2) = {screening_median} := by
  change medianThree {baseline[0]} {baseline[1]} {baseline[2]} =
      {baseline_median} ∧
    medianThree {screening[0]} {screening[1]} {screening[2]} =
      {screening_median}
  norm_num [medianThree]
"""
        )
        timing_checks[-1] = f"/-- Dataset congelado: `{name}`. -/\n" + timing_checks[-1]
    content = f"""import PerfisMinimax.EstimacaoEmpirica

namespace PerfisMinimax

/-!
Replay gerado deterministicamente de dois artefatos congelados.
SHA-256 disponibilidade: `{source_hashes['availability']}`.
SHA-256 benchmark externo: `{source_hashes['benchmark']}`.
-/

def publishedMaskCounts : Fin {len(counts)} → ℕ := {natural_vector(counts)}

theorem publishedMaskCounts_total :
    (∑ mask, publishedMaskCounts mask) = {calibration_records} := by
  norm_num [publishedMaskCounts, Fin.sum_univ_succ]

theorem publishedEmpiricalDistribution_normalized :
    (∑ mask, empiricalMass publishedMaskCounts {calibration_records} mask) = 1 :=
  empiricalMass_sum_one publishedMaskCounts {calibration_records}
    (by omega) publishedMaskCounts_total

theorem publishedCollectiveExcess_positive :
    (0 : ℚ) < {rational(positive_block['delta_lower'])} ∧
      {rational(positive_block['global']['lower'])} -
        {rational(positive_block['pairwise_upper'])} =
          {rational(positive_block['delta_lower'])} := by
  norm_num

{chr(10).join(timing_defs)}

{chr(10).join(timing_checks)}
end PerfisMinimax
"""
    OUTPUT.write_text(content, encoding="utf-8")
    print(OUTPUT)
    print(json.dumps(source_hashes, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
