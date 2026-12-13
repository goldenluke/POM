#!/usr/bin/env python3
"""Gera e audita replays Lean de uma execução Python racional."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any

from certified_runtime import (
    BilateralDecision,
    bilateral_decision,
    certified_scheduler_choice,
    executable_bilateral_survivors,
    global_bilateral_gap,
)
from pom_audit.finite_solver_exact import solve_kernel_exact
from pom_audit.general_kernel import verify_solver_result


ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "witness_optimization" / "results" / "python_lean_conformance.json"
LEAN_OUTPUT = (
    ROOT / "teoria" / "lean" / "PerfisMinimax" / "PythonRuntimeReplay.lean"
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction_text(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else str(value)


def lean_rational(value: Any) -> str:
    rational = Fraction(value)
    if rational.denominator == 1:
        return f"({rational.numerator} : ℚ)"
    return (
        f"(({rational.numerator} : ℚ) / "
        f"({rational.denominator} : ℚ))"
    )


def lean_vector(values: list[Any]) -> str:
    return "![" + ", ".join(lean_rational(value) for value in values) + "]"


def lean_matrix(rows: list[list[Any]]) -> str:
    return "![\n    " + ",\n    ".join(lean_vector(row) for row in rows) + "\n  ]"


def solver_fixture() -> tuple[list[list[Fraction]], list[Fraction], list[Fraction]]:
    counts = [
        [0, 1, 4, 2, 0, 1],
        [3, 1, 1, 5, 0, 3],
        [3, 0, 1, 1, 5, 0],
        [5, 5, 3, 1, 0, 5],
        [5, 5, 4, 0, 2, 4],
        [3, 0, 2, 1, 3, 0],
    ]
    kernel = [
        [Fraction(value, sum(row)) for value in row]
        for row in counts
    ]
    targets = [
        Fraction(1), Fraction(-3), Fraction(-1),
        Fraction(2), Fraction(0), Fraction(4),
    ]
    scales = [
        Fraction(2), Fraction(2), Fraction(2),
        Fraction(2), Fraction(1), Fraction(3),
    ]
    return kernel, targets, scales


def render_lean(
    kernel: list[list[Fraction]],
    targets: list[Fraction],
    scales: list[Fraction],
    result: dict[str, Any],
    source_hashes: dict[str, str],
) -> str:
    hashes = ", ".join(
        f"`{name}`={digest}" for name, digest in sorted(source_hashes.items())
    )
    return f"""import PerfisMinimax.CertificateReplay
import PerfisMinimax.EscalonadorCertificado

namespace PerfisMinimax

/-!
Replay gerado de uma execução Python racional vinculada às fontes por SHA-256.
{hashes}
-/

def pythonSolverReplayData : RationalKernelData 6 6 where
  kernel := {lean_matrix(kernel)}
  target := {lean_vector(targets)}
  scale := {lean_vector(scales)}

def pythonSolverReplayCertificate : RationalMinimaxCertificate 6 6 where
  decoder := {lean_vector(result["decoder"])}
  prior := {lean_vector(result["prior"])}
  signed := {lean_matrix(result["signed"])}
  lower := {lean_rational(result["lower"])}
  upper := {lean_rational(result["upper"])}

theorem pythonSolverReplay_check :
    rationalCertificateChecker pythonSolverReplayData
      pythonSolverReplayCertificate = true := by
  apply (rationalCertificateChecker_eq_true_iff _ _).2
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> norm_num [pythonSolverReplayData]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [pythonSolverReplayData, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;> norm_num [pythonSolverReplayData]
  constructor
  · intro i
    fin_cases i <;> norm_num [pythonSolverReplayCertificate]
  constructor
  · norm_num [pythonSolverReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro v
    fin_cases v <;>
      norm_num [pythonSolverReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
        abs_of_nonneg]
  constructor
  · norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
      rationalDualValue, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [pythonSolverReplayData, pythonSolverReplayCertificate,
        rationalRowLoss, Fin.sum_univ_succ, abs_of_nonneg]
  · norm_num [pythonSolverReplayCertificate]

theorem pythonSolverReplay_minimax_exact :
    IsRationalMinimaxValue pythonSolverReplayData (by omega)
      pythonSolverReplayCertificate.upper :=
  rationalCertificateChecker_sound pythonSolverReplayData
    pythonSolverReplayCertificate (by omega) pythonSolverReplay_check

def pythonRuntimeCandidates : List (Fin 4) := [0, 1, 2, 3]
def pythonRuntimeSurvivors : List (Fin 4) := [0, 1, 3]
def pythonRuntimeLower : Fin 4 → ℚ :=
  ![((1 : ℚ) / 3), ((2 : ℚ) / 5), ((1 : ℚ) / 2), ((1 : ℚ) / 3)]
def pythonRuntimeUpper : Fin 4 → ℚ :=
  ![((1 : ℚ) / 2), ((2 : ℚ) / 5), ((3 : ℚ) / 4), ((1 : ℚ) / 2)]
def pythonRuntimeRisk : Fin 4 → ℚ :=
  ![((5 : ℚ) / 12), ((2 : ℚ) / 5), ((2 : ℚ) / 3), ((1 : ℚ) / 2)]

theorem pythonRuntime_decision_replay :
    bilateralDecision (1 / 3) (1 / 2) (1 / 2) = .refine ∧
    bilateralDecision (2 / 5) (2 / 5) (1 / 2) = .accept ∧
    bilateralDecision (1 / 2) (3 / 4) (1 / 2) = .discard := by
  norm_num [bilateralDecision]

theorem pythonRuntime_survivors_replay :
    executableBilateralSurvivors pythonRuntimeCandidates
      pythonRuntimeLower pythonRuntimeUpper (1 / 2) =
        pythonRuntimeSurvivors := by
  norm_num [executableBilateralSurvivors, bilateralDecision,
    pythonRuntimeCandidates, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper]

theorem pythonRuntime_choice_replay :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 15) = some 1 := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_choice_rejects_smaller_gap :
    certifiedSchedulerChoice pythonRuntimeSurvivors
      pythonRuntimeLower pythonRuntimeUpper (1 / 16) = none := by
  norm_num [certifiedSchedulerChoice, pythonRuntimeSurvivors,
    pythonRuntimeLower, pythonRuntimeUpper, List.argmin, List.argAux]

theorem pythonRuntime_choice_sound :
    ∀ candidate ∈ pythonRuntimeCandidates,
      pythonRuntimeRisk 1 ≤ pythonRuntimeRisk candidate + (1 / 15) := by
  intro candidate hcandidate
  fin_cases candidate <;>
    norm_num [pythonRuntimeRisk]

end PerfisMinimax
"""


def main() -> int:
    kernel, targets, scales = solver_fixture()
    result = solve_kernel_exact(
        kernel, targets, scales, require_exact=True
    )
    certificate = verify_solver_result(kernel, targets, result, scales)
    if not certificate["optimal"] or certificate["gap"] != 0:
        raise AssertionError("o solver não produziu certificado exato")

    candidates = (0, 1, 2, 3)
    lower = {0: Fraction(1, 3), 1: Fraction(2, 5),
             2: Fraction(1, 2), 3: Fraction(1, 3)}
    upper = {0: Fraction(1, 2), 1: Fraction(2, 5),
             2: Fraction(3, 4), 3: Fraction(1, 2)}
    risks = {0: Fraction(5, 12), 1: Fraction(2, 5),
             2: Fraction(2, 3), 3: Fraction(1, 2)}
    incumbent = Fraction(1, 2)
    survivors = executable_bilateral_survivors(
        candidates, lower.__getitem__, upper.__getitem__, incumbent
    )
    gap = global_bilateral_gap(
        survivors, lower.__getitem__, upper.__getitem__
    )
    if survivors != (0, 1, 3) or gap != Fraction(1, 15):
        raise AssertionError("traço racional do escalonador divergiu")
    chosen = certified_scheduler_choice(
        survivors, lower.__getitem__, upper.__getitem__, gap
    )
    if chosen != 1:
        raise AssertionError("escolha do escalonador divergiu")
    if any(not lower[i] <= risks[i] <= upper[i] for i in candidates):
        raise AssertionError("intervalo inválido no traço")
    if any(risks[chosen] > risks[i] + gap for i in candidates):
        raise AssertionError("escolha fora do gap certificado")

    branch_cases = 0
    observed: set[BilateralDecision] = set()
    for low, high, current in product(range(-3, 4), repeat=3):
        decision = bilateral_decision(low, high, current)
        expected = (
            BilateralDecision.DISCARD if current <= low
            else BilateralDecision.ACCEPT if high < current
            else BilateralDecision.REFINE
        )
        if decision is not expected:
            raise AssertionError("ramo bilateral divergente")
        branch_cases += 1
        observed.add(decision)
    if observed != set(BilateralDecision):
        raise AssertionError("cobertura incompleta dos ramos")

    sources = {
        "certified_runtime.py": ROOT / "witness_optimization" /
            "certified_runtime.py",
        "finite_solver_exact.py": ROOT / "pom_clinical_audit" / "src" /
            "pom_audit" / "finite_solver_exact.py",
        "general_kernel.py": ROOT / "pom_clinical_audit" / "src" /
            "pom_audit" / "general_kernel.py",
        "minimax.py": ROOT / "pom_clinical_audit" / "src" /
            "pom_audit" / "minimax.py",
    }
    source_hashes = {name: sha256(path) for name, path in sources.items()}
    LEAN_OUTPUT.write_text(
        render_lean(kernel, targets, scales, result, source_hashes),
        encoding="utf-8",
    )
    report = {
        "status": "python_lean_conformance_passed",
        "solver": {
            "histories": len(targets),
            "outputs": len(kernel[0]),
            "method": result["method"],
            "source_method": result["source_method"],
            "lower": fraction_text(result["lower"]),
            "upper": fraction_text(result["upper"]),
            "gap": fraction_text(result["gap"]),
            "python_certificate_optimal": certificate["optimal"],
            "complementary_slackness": certificate["complementary_slackness"],
            "decoder_is_bayes_for_prior": certificate["decoder_is_bayes_for_prior"],
        },
        "scheduler": {
            "candidates": list(candidates),
            "survivors": list(survivors),
            "choice": chosen,
            "epsilon": fraction_text(gap),
            "smaller_epsilon_rejected": certified_scheduler_choice(
                survivors, lower.__getitem__, upper.__getitem__, Fraction(1, 16)
            ) is None,
            "branch_cases_checked": branch_cases,
            "branches_observed": sorted(decision.value for decision in observed),
            "bounds_valid": True,
            "choice_epsilon_optimal": True,
        },
        "source_sha256": source_hashes,
        "lean_replay": str(LEAN_OUTPUT.relative_to(ROOT)),
        "lean_replay_sha256": sha256(LEAN_OUTPUT),
    }
    OUTPUT.write_text(
        json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(LEAN_OUTPUT)
    print(OUTPUT)
    print(json.dumps({"status": report["status"], "solver_gap": "0",
                      "scheduler_cases": branch_cases}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
