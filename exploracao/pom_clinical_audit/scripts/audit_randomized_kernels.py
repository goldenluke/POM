#!/usr/bin/env python3
"""Auditoria determinística de certificados em kernels racionais aleatórios.

O programa não constitui uma demonstração matemática nem um teste estatístico.
Ele procura regressões entre o solucionador e o verificador racional
independente em uma família reproduzível de instâncias pequenas.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from random import Random
from typing import Any

from pom_audit.finite_solver_exact import solve_kernel_exact
from pom_audit.general_kernel import verify_solver_result
from pom_audit.minimax import solve_kernel as solve_kernel_frozen


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser(
        description="Audita certificados exatos em kernels racionais pseudoaleatórios.",
    )
    command.add_argument("--seed", type=int, default=20261210)
    command.add_argument("--cases", type=int, default=100)
    command.add_argument("--max-histories", type=int, default=5)
    command.add_argument("--max-outputs", type=int, default=5)
    command.add_argument(
        "--output",
        type=Path,
        help="arquivo JSON opcional; casos com gap são gravados integralmente",
    )
    command.add_argument(
        "--require-exact",
        action="store_true",
        help="retorna código não nulo depois de registrar todos os gaps",
    )
    command.add_argument(
        "--solver",
        choices=("exact", "frozen"),
        default="exact",
        help="extensão racional pós-estudo ou solucionador clínico congelado",
    )
    return command


def rational_kernel(rng: Random, histories: int, outputs: int) -> list[list[F]]:
    kernel: list[list[F]] = []
    for _ in range(histories):
        counts = [rng.randint(0, 5) for _ in range(outputs)]
        if sum(counts) == 0:
            counts[rng.randrange(outputs)] = 1
        total = sum(counts)
        kernel.append([F(value, total) for value in counts])
    return kernel


def fraction_text(value: F) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def run_audit(
    *,
    seed: int,
    cases: int,
    max_histories: int,
    max_outputs: int,
    solver_mode: str = "exact",
) -> dict[str, Any]:
    if cases < 1 or max_histories < 2 or max_outputs < 2:
        raise ValueError("use cases >= 1 e dimensões máximas >= 2")
    if solver_mode not in {"exact", "frozen"}:
        raise ValueError("solver_mode deve ser 'exact' ou 'frozen'")
    solver = solve_kernel_exact if solver_mode == "exact" else solve_kernel_frozen
    rng = Random(seed)
    methods: dict[str, int] = {}
    largest_denominator = 1
    exact_certificates = 0
    largest_gap = F(0)
    problematic_cases: list[dict[str, Any]] = []
    for case in range(cases):
        histories = rng.randint(2, max_histories)
        outputs = rng.randint(2, max_outputs)
        kernel = rational_kernel(rng, histories, outputs)
        targets = [F(rng.randint(-3, 4)) for _ in range(histories)]
        scales = [F(rng.randint(1, 3)) for _ in range(histories)]
        result = solver(kernel, targets, scales)
        certificate = verify_solver_result(kernel, targets, result, scales)
        method = str(result.get("method", "não informado"))
        methods[method] = methods.get(method, 0) + 1
        if certificate["optimal"]:
            exact_certificates += 1
        else:
            largest_gap = max(largest_gap, certificate["gap"])
            problematic_cases.append(
                {
                    "case": case,
                    "histories": histories,
                    "outputs": outputs,
                    "kernel": [
                        [fraction_text(value) for value in row]
                        for row in kernel
                    ],
                    "targets": [fraction_text(value) for value in targets],
                    "scales": [fraction_text(value) for value in scales],
                    "method": method,
                    "lower": fraction_text(certificate["lower"]),
                    "upper": fraction_text(certificate["upper"]),
                    "gap": fraction_text(certificate["gap"]),
                    "gap_float": float(certificate["gap"]),
                    "decoder": [
                        fraction_text(value)
                        for value in certificate["primal"]["decoder"]
                    ],
                    "prior": [
                        fraction_text(value)
                        for value in certificate["dual"]["prior"]
                    ],
                }
            )
        rational_values = (
            certificate["primal"]["losses"]
            + certificate["dual"]["prior"]
            + certificate["dual"]["column_values"]
        )
        largest_denominator = max(
            largest_denominator,
            *(value.denominator for value in rational_values),
        )
    return {
        "seed": seed,
        "solver_mode": solver_mode,
        "cases": cases,
        "histories_range": [2, max_histories],
        "outputs_range": [2, max_outputs],
        "exact_certificates": exact_certificates,
        "positive_gap_certificates": len(problematic_cases),
        "all_certificates_exact": not problematic_cases,
        "largest_gap": fraction_text(largest_gap),
        "largest_gap_float": float(largest_gap),
        "methods": dict(sorted(methods.items())),
        "largest_denominator_observed": largest_denominator,
        "problematic_cases": problematic_cases,
        "interpretation": (
            "auditoria de regressão reproduzível com verificação racional "
            "independente; não prova correção universal nem desempenho estatístico"
        ),
    }


def main() -> int:
    args = parser().parse_args()
    result = run_audit(
        seed=args.seed,
        cases=args.cases,
        max_histories=args.max_histories,
        max_outputs=args.max_outputs,
        solver_mode=args.solver,
    )
    rendered = json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 1 if args.require_exact and not result["all_certificates_exact"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
