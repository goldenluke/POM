#!/usr/bin/env python3
"""Gera um replay Lean determinístico de certificados racionais publicados."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
SOURCE = (
    ROOT
    / "pom_clinical_audit"
    / "results"
    / "general_kernel_theory_demo"
    / "certificate.json"
)
OUTPUT = (
    ROOT
    / "teoria"
    / "lean"
    / "PerfisMinimax"
    / "CertificateReplay.lean"
)


def rational(value: object) -> str:
    fraction = Fraction(str(value))
    if fraction.denominator == 1:
        return f"({fraction.numerator} : ℚ)"
    return (
        f"(({fraction.numerator} : ℚ) / "
        f"({fraction.denominator} : ℚ))"
    )


def vector(values: list[object]) -> str:
    return "![" + ", ".join(rational(value) for value in values) + "]"


def matrix(rows: list[list[object]]) -> str:
    return "![\n    " + ",\n    ".join(vector(row) for row in rows) + "\n  ]"


def main() -> int:
    payload = json.loads(SOURCE.read_text(encoding="utf-8"))
    problem = payload["problem"]
    certificate = payload["global"]
    histories = int(problem["histories"])
    outputs = int(problem["outputs"])
    if len(problem["kernel"]) != histories:
        raise ValueError("número de linhas incompatível")
    if any(len(row) != outputs for row in problem["kernel"]):
        raise ValueError("número de colunas incompatível")
    if len(certificate["signed"]) != histories:
        raise ValueError("certificado assinado incompatível")
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    content = f"""import PerfisMinimax.SolverCertificado

namespace PerfisMinimax

/-!
Replay racional gerado deterministicamente a partir do certificado publicado.
SHA-256 do artefato de origem: `{digest}`.
-/

def publishedReplayData : RationalKernelData {histories} {outputs} where
  kernel := {matrix(problem["kernel"])}
  target := {vector(problem["targets"])}
  scale := {vector(problem["scales"])}

def publishedReplayCertificate : RationalMinimaxCertificate {histories} {outputs} where
  decoder := {vector(certificate["decoder"])}
  prior := {vector(certificate["prior"])}
  signed := {matrix(certificate["signed"])}
  lower := {rational(certificate["lower"])}
  upper := {rational(certificate["upper"])}

theorem publishedReplay_check :
    rationalCertificateChecker publishedReplayData
      publishedReplayCertificate = true := by
  apply (rationalCertificateChecker_eq_true_iff _ _).2
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [publishedReplayData]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [publishedReplayData, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;> norm_num [publishedReplayData]
  constructor
  · intro i
    fin_cases i <;> norm_num [publishedReplayCertificate]
  constructor
  · norm_num [publishedReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro v
    fin_cases v <;>
      norm_num [publishedReplayCertificate, Fin.sum_univ_succ]
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;>
      norm_num [publishedReplayData, publishedReplayCertificate,
        abs_of_nonneg]
  constructor
  · norm_num [publishedReplayData, publishedReplayCertificate,
      rationalDualValue, Fin.sum_univ_succ]
  constructor
  · intro i
    fin_cases i <;>
      norm_num [publishedReplayData, publishedReplayCertificate,
        rationalRowLoss, Fin.sum_univ_succ, abs_of_nonneg]
  · norm_num [publishedReplayCertificate]

theorem publishedReplay_minimax_exact :
    IsRationalMinimaxValue publishedReplayData (by omega)
      publishedReplayCertificate.upper :=
  rationalCertificateChecker_sound publishedReplayData
    publishedReplayCertificate (by omega) publishedReplay_check

end PerfisMinimax
"""
    OUTPUT.write_text(content, encoding="utf-8")
    print(OUTPUT)
    print(digest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
