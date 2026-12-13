#!/usr/bin/env python3
"""Gera certificados exatos para H1 e para a restrição de intervenção."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
from typing import Any

from pom_audit.general_kernel import verify_minimax_certificate
from pom_audit.screening import (
    exact_obstruction_profile,
    intervention_budget_certificate,
    threshold_order_from_profile,
    verify_preserved_output_intervention,
)


ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"


def serialize(value: Any) -> Any:
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(key): serialize(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serialize(item) for item in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    raise TypeError(type(value))


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def profile_summary(profile: dict[str, Any]) -> dict[str, Any]:
    return {
        "risks": [row["risk"] for row in profile["rows"]],
        "witnesses": [row["witness"] for row in profile["rows"]],
        "global_risk": profile["global_risk"],
        "critical_order": profile["critical_order"],
        "threshold_order_at_one_third": threshold_order_from_profile(profile, F(1, 3)),
        "solver_calls": profile["solver_calls"],
    }


def uniform_star_problem(histories: int) -> tuple[list[list[F]], list[F]]:
    """Estrela uniforme: um centro de alvo zero e folhas de alvo um."""

    if histories < 2:
        raise ValueError("a estrela uniforme requer ao menos dois históricos")
    leaves = histories - 1
    kernel = [[F(1, leaves)] * leaves]
    kernel.extend(
        [
            [F(int(output == leaf)) for output in range(leaves)]
            for leaf in range(leaves)
        ]
    )
    return kernel, [F(0), *([F(1)] * leaves)]


def uniform_star_profile_value(histories: int, order: int) -> F:
    """Valor fechado O_k=(k-1)/(n+k-2) da estrela uniforme."""

    if histories < 2 or order < 1 or order > histories:
        raise ValueError("histórias ou ordem fora do domínio da fórmula")
    return F(order - 1, histories + order - 2)


def uniform_star_subset_certificate(histories: int, order: int) -> dict[str, Any]:
    """Certificado primal--dual da subfamília centro mais folhas."""

    kernel, targets = uniform_star_problem(histories)
    leaves = histories - 1
    selected_leaves = order - 1
    subset = (0, *range(1, order))
    sub_kernel = [kernel[index] for index in subset]
    sub_targets = [targets[index] for index in subset]
    denominator = leaves + selected_leaves
    action = F(leaves, denominator)
    decoder = [
        action if output < selected_leaves else F(0)
        for output in range(leaves)
    ]
    prior = [
        F(leaves, denominator),
        *([F(1, denominator)] * selected_leaves),
    ]
    certificate = verify_minimax_certificate(
        sub_kernel,
        sub_targets,
        decoder,
        prior,
    )
    expected = uniform_star_profile_value(histories, order)
    if not certificate["optimal"] or certificate["lower"] != expected:
        raise ArithmeticError("certificado da estrela uniforme não fechou")
    return {
        "order": order,
        "subset": subset,
        "decoder": decoder,
        "prior": prior,
        "risk": expected,
        "certificate": certificate,
    }


def uniform_star_family(max_histories: int = 8) -> list[dict[str, Any]]:
    """Enumera e certifica a família uniforme até o limite declarado."""

    if max_histories < 2:
        raise ValueError("limite de histórias inválido")
    cases: list[dict[str, Any]] = []
    for histories in range(2, max_histories + 1):
        kernel, targets = uniform_star_problem(histories)
        profile = exact_obstruction_profile(
            kernel,
            targets,
            max_histories=max_histories,
        )
        expected = [
            uniform_star_profile_value(histories, order)
            for order in range(1, histories + 1)
        ]
        observed = [row["risk"] for row in profile["rows"]]
        if observed != expected:
            raise ArithmeticError(
                f"perfil uniforme n={histories} diverge da fórmula fechada"
            )
        if profile["critical_order"] != histories or profile["global_risk"] != F(1, 2):
            raise ArithmeticError("ordem crítica ou risco global uniforme incorreto")
        cases.append(
            {
                "histories": histories,
                "kernel": kernel,
                "targets": targets,
                "closed_profile": expected,
                "enumerated_profile": observed,
                "pairwise_risk": expected[1],
                "global_risk": profile["global_risk"],
                "critical_order": profile["critical_order"],
                "solver_calls": profile["solver_calls"],
                "witness_certificates": [
                    uniform_star_subset_certificate(histories, order)
                    for order in range(1, histories + 1)
                ],
            }
        )
    return cases


def main() -> int:
    targets = [F(0), F(0), F(1)]
    kernel_a = [
        [F(2, 3), F(1, 3), F(0)],
        [F(0), F(1), F(0)],
        [F(2, 3), F(0), F(1, 3)],
    ]
    decoder_a = [F(1, 2), F(0), F(1)]
    prior_a = [F(1, 2), F(0), F(1, 2)]
    kernel_b = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    decoder_b = [F(0), F(2, 3), F(2, 3)]
    prior_b = [F(1, 3), F(1, 3), F(1, 3)]

    certificate_a = verify_minimax_certificate(
        kernel_a, targets, decoder_a, prior_a
    )
    certificate_b = verify_minimax_certificate(
        kernel_b, targets, decoder_b, prior_b
    )
    if not certificate_a["optimal"] or not certificate_b["optimal"]:
        raise ArithmeticError("um certificado diagnóstico não fechou gap zero")
    profile_a = exact_obstruction_profile(kernel_a, targets)
    profile_b = exact_obstruction_profile(kernel_b, targets)
    summary_a = profile_summary(profile_a)
    summary_b = profile_summary(profile_b)
    if summary_a["global_risk"] != summary_b["global_risk"]:
        raise ArithmeticError("os riscos globais deveriam coincidir")
    if summary_a["risks"] == summary_b["risks"]:
        raise ArithmeticError("os perfis deveriam ser distintos")

    budget = intervention_budget_certificate(
        kernel_b,
        targets,
        decoder_b,
        prior_b,
        touched_outputs=[1],
        desired_risk=F(0),
    )
    modified = [
        [F(1, 2), F(0), F(1, 4), F(1, 4)],
        [F(1, 2), F(1, 2), F(0), F(0)],
        [F(0), F(1, 2), F(0), F(1, 2)],
    ]
    preservation = verify_preserved_output_intervention(
        kernel_b,
        modified,
        targets,
        decoder_b,
        prior_b,
        touched_outputs=[1],
        preserved_output_map={0: 0, 2: 1},
    )
    uniform_cases = uniform_star_family(8)
    payload = {
        "status": "exact_core_certificates_complete",
        "diagnostic_h1": {
            "targets": targets,
            "representation_a": {
                "kernel": kernel_a,
                "decoder": decoder_a,
                "prior": prior_a,
                "certificate": certificate_a,
                "profile": summary_a,
                "pairwise_risk": summary_a["risks"][1],
                "collective_excess": summary_a["global_risk"] - summary_a["risks"][1],
            },
            "representation_b": {
                "kernel": kernel_b,
                "decoder": decoder_b,
                "prior": prior_b,
                "certificate": certificate_b,
                "profile": summary_b,
                "pairwise_risk": summary_b["risks"][1],
                "collective_excess": summary_b["global_risk"] - summary_b["risks"][1],
            },
            "conclusion": "same_global_risk_different_exact_profiles",
        },
        "uniform_star_theorem": {
            "formula": "O_k=(k-1)/(n+k-2)",
            "domain": "n>=2, 1<=k<=n",
            "global_risk": "1/2",
            "critical_order": "n",
            "cases": uniform_cases,
            "scope": "uniform_center_over_deterministic_leaf_outputs",
        },
        "constructive_h3": {
            "budget_certificate": budget,
            "refined_kernel_example": modified,
            "preservation_certificate": preservation,
            "scope": "necessary_condition_only_not_attainability",
        },
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    result_path = RESULTS / "core_certificates.json"
    result_path.write_text(
        json.dumps(serialize(payload), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    manifest = {
        "result": str(result_path.relative_to(ROOT)),
        "result_sha256": sha256(result_path),
        "script": Path(__file__).name,
        "script_sha256": sha256(Path(__file__)),
    }
    (RESULTS / "core_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            serialize(
                {
                    "status": payload["status"],
                    "profile_a": summary_a["risks"],
                    "profile_b": summary_b["risks"],
                    "uniform_star_formula": payload["uniform_star_theorem"]["formula"],
                    "uniform_star_verified_n": [
                        case["histories"] for case in uniform_cases
                    ],
                    "uniform_star_n8_profile": uniform_cases[-1]["closed_profile"],
                    "h3_post_intervention_lower_bound": budget[
                        "post_intervention_lower_bound"
                    ],
                }
            ),
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
