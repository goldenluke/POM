#!/usr/bin/env python3
"""Gera um certificado reproduzível para um kernel finito não estrelado."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from typing import Any

from pom_audit.general_kernel import (
    critical_witness_by_enumeration,
    dual_bayes_certificate,
    helly_witness_bound,
    rational_summary,
    support_witness_from_certificate,
    verify_solver_result,
)
from pom_audit.minimax import solve_kernel


PROJECT = Path(__file__).resolve().parent
WORKSPACE = PROJECT.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def exact_matrix(matrix: list[list[F]]) -> list[list[str]]:
    return [[str(value) for value in row] for row in matrix]


def solve_exact(kernel: list[list[F]], targets: list[F], scales: list[F]) -> tuple[dict[str, Any], dict[str, Any]]:
    result = solve_kernel(kernel, targets, scales)
    certificate = verify_solver_result(kernel, targets, result, scales)
    if not certificate["optimal"]:
        raise ArithmeticError("o solucionador não forneceu certificado exato")
    return result, certificate


def main() -> None:
    kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    targets = [F(0), F(0), F(1)]
    scales = [F(1), F(1), F(1)]
    result, certificate = solve_exact(kernel, targets, scales)
    support = support_witness_from_certificate(
        kernel,
        targets,
        result["decoder"],
        result["prior"],
        scales,
    )

    pair_rows = []
    for left, right in combinations(range(len(targets)), 2):
        pair_kernel = [kernel[left], kernel[right]]
        pair_targets = [targets[left], targets[right]]
        pair_scales = [scales[left], scales[right]]
        pair_result, pair_certificate = solve_exact(pair_kernel, pair_targets, pair_scales)
        pair_rows.append(
            {
                "indices": [left, right],
                "risk": str(pair_certificate["lower"]),
                "decoder": [str(value) for value in pair_result["decoder"]],
                "prior": [str(value) for value in pair_result["prior"]],
            }
        )

    profile = []
    cumulative = F(0)
    cumulative_witness: tuple[int, ...] = (0,)
    for order in range(1, len(targets) + 1):
        level_best = F(0)
        level_witness: tuple[int, ...] = (0,)
        for subset in combinations(range(len(targets)), order):
            _, sub_certificate = solve_exact(
                [kernel[index] for index in subset],
                [targets[index] for index in subset],
                [scales[index] for index in subset],
            )
            if sub_certificate["lower"] > level_best or level_witness == (0,):
                level_best = sub_certificate["lower"]
                level_witness = subset
        if level_best > cumulative:
            cumulative = level_best
            cumulative_witness = level_witness
        profile.append(
            {
                "order": order,
                "risk": str(cumulative),
                "witness": list(cumulative_witness),
            }
        )

    critical = critical_witness_by_enumeration(kernel, targets, scales)
    dual = dual_bayes_certificate(kernel, targets, result["prior"], scales)
    maximum_pair = max(F(row["risk"]) for row in pair_rows)

    duplicate_kernel = [[F(1)], [F(1)], [F(1)]]
    duplicate_targets = [F(0), F(0), F(1)]
    duplicate_prior = [F(1, 4), F(1, 4), F(1, 2)]
    duplicate_decoder = [F(1, 2)]
    duplicate_support = support_witness_from_certificate(
        duplicate_kernel,
        duplicate_targets,
        duplicate_decoder,
        duplicate_prior,
    )
    duplicate_critical = critical_witness_by_enumeration(
        duplicate_kernel,
        duplicate_targets,
    )

    payload = {
        "study_status": {
            "mathematical_demo": True,
            "empirical_validation": False,
            "solver_used_only_to_propose_certificates": True,
            "certificates_recomputed_with_fraction_arithmetic": True,
        },
        "problem": {
            "kernel": exact_matrix(kernel),
            "targets": [str(value) for value in targets],
            "scales": [str(value) for value in scales],
            "histories": len(targets),
            "outputs": len(kernel[0]),
            "structure": "stochastic_cycle_without_deterministic_leaves",
        },
        "global": {
            **rational_summary(certificate),
            "decoder": [str(value) for value in result["decoder"]],
            "prior": [str(value) for value in result["prior"]],
            "dual_bayes_decoder": [str(value) for value in dual["bayes_decoder"]],
            "signed": exact_matrix(dual["signed"]),
        },
        "pairs": pair_rows,
        "maximum_pair_risk": str(maximum_pair),
        "collective_excess": str(certificate["lower"] - maximum_pair),
        "profile": profile,
        "critical": {
            "order": critical["critical_order"],
            "witness": list(critical["witness"]),
            "risk": str(critical["risk"]),
            "helly_bound": critical["helly_bound"],
        },
        "support_witness": {
            "indices": support["indices"],
            "risk": str(support["risk"]),
        },
        "nonminimal_optimal_support_example": {
            "optimal_prior": [str(value) for value in duplicate_prior],
            "support_size": len(duplicate_support["indices"]),
            "critical_order": duplicate_critical["critical_order"],
            "interpretation": "um suporte ótimo fornece testemunha, mas não precisa ter cardinalidade mínima",
        },
        "theorem_checks": {
            "global_gap_zero": certificate["gap"] == 0,
            "dual_support_preserves_global_risk": support["risk"] == certificate["lower"],
            "critical_order_within_helly_bound": critical["critical_order"]
            <= helly_witness_bound(len(targets), len(kernel[0])),
            "strict_collective_excess": certificate["lower"] > maximum_pair,
        },
    }

    output = PROJECT / "results" / "general_kernel_theory_demo"
    output.mkdir(parents=True, exist_ok=True)
    result_path = output / "certificate.json"
    result_path.write_text(
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False),
        encoding="utf-8",
    )

    report_path = PROJECT / "reports" / "demonstracao_kernel_finito_geral.md"
    report = rf"""# Demonstração exata em um kernel estocástico finito não estrelado

## Instância

Considere três históricos, três saídas e escalas unitárias:

$$
K=\begin{{pmatrix}}
1/2&1/2&0\\
1/2&0&1/2\\
0&1/2&1/2
\end{{pmatrix}},\qquad g=(0,0,1).
$$

Todas as linhas são estocásticas; não há folhas determinísticas. O suporte forma um ciclo de sobreposições.

## Certificado global

O decodificador certificado é $a=({', '.join(str(value) for value in result['decoder'])})$ e a mistura dual é $\lambda=({', '.join(str(value) for value in result['prior'])})$. A recomputação racional por medianas ponderadas fornece

$$
\mathcal S={certificate['lower']},\qquad
\max_{{|J|\le 2}}\mathcal S_J={maximum_pair},\qquad
\Delta_{{\mathrm{{col}}}}={certificate['lower'] - maximum_pair}.
$$

Os limites primal e dual coincidem, a folga é zero e os três históricos ativos atingem o risco global.

## Perfil

| Ordem | Risco acumulado | Testemunha |
|---:|---:|---|
"""
    for row in profile:
        report += f"| {row['order']} | {row['risk']} | `{row['witness']}` |\n"
    report += rf"""

A primeira obstrução estritamente coletiva e a ordem crítica são ambas iguais a {critical['critical_order']}. O limite universal de Helly, já truncado pelo número de históricos, é {critical['helly_bound']} e é atingido nesta instância.

## Cuidado sobre suportes duais

O suporte de uma mistura ótima é sempre uma testemunha, mas não precisa ser uma testemunha de cardinalidade mínima. Em uma instância com dois históricos duplicados de alvo zero e um histórico de alvo um, a mistura $(1/4,1/4,1/2)$ é ótima e tem suporte três, enquanto a ordem crítica é dois. Portanto, a ordem crítica é o **menor** suporte entre todas as misturas ótimas, não o tamanho de uma mistura ótima arbitrária.

## Escopo

Esta é uma verificação matemática sintética. Ela demonstra a dualidade, a certificação racional, o excesso coletivo e a interpretação por suporte em uma instância geral pequena; não constitui evidência clínica nem estabelece prioridade bibliográfica.
"""
    report_path.write_text(report, encoding="utf-8")

    code_files = [
        Path(__file__),
        PROJECT / "src" / "pom_audit" / "finite_solver.py",
        PROJECT / "src" / "pom_audit" / "general_kernel.py",
        PROJECT / "src" / "pom_audit" / "minimax.py",
        PROJECT / "tests" / "test_general_kernel.py",
        WORKSPACE / "Perfis_de_Obstrucoes_Minimax_em_Kernels_Estocasticos_Finitos.md",
        WORKSPACE / "revisao_bibliografica_pom_kernels_finitos.md",
    ]
    manifest = {
        "certificate_sha256": sha256(result_path),
        "report_sha256": sha256(report_path),
        "code_and_article_sha256": {
            str(path.relative_to(WORKSPACE)): sha256(path) for path in code_files
        },
    }
    manifest_path = output / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False),
        encoding="utf-8",
    )
    print(f"CERTIFICATE={result_path}")
    print(f"REPORT={report_path}")
    print(f"MANIFEST={manifest_path}")


if __name__ == "__main__":
    main()
