#!/usr/bin/env python3
"""Gera certificados das cotas universais, complexidade e transferência."""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
REPOSITORY = ROOT.parent
THEORY_CODE = REPOSITORY / "teoria" / "codigo"
if str(THEORY_CODE) not in sys.path:
    sys.path.insert(0, str(THEORY_CODE))

from pom_audit.screening import exact_obstruction_profile
from perfis_minimax.resultados_estruturais import (
    extremal_support_rigidity_certificate,
    five_history_weighted_profile,
    local_rank_profile_bound,
    minimum_enlarged_action_dimension,
    scalar_profile_graph_envelope,
    vector_extended_profile_is_admissible,
    vector_extremal_block_envelope,
    weighted_hypergraph_density_profile,
)
from structural_theorems import (
    ambiguous_output_count,
    complete_pair_kernel,
    complete_subset_certificate,
    fixed_prior_stability_bound,
    graph_pair_kernel,
    helly_critical_order_bound,
    maximum_clique_size,
    profile_milp_value,
    power_subset_certificate,
    vector_profile_coefficient,
)


RESULTS = ROOT / "results"
OUTPUT = RESULTS / "structural_certificates.json"
MANIFEST = RESULTS / "structural_manifest.json"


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
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extremal_cases() -> tuple[list[dict[str, Any]], int]:
    cases: list[dict[str, Any]] = []
    certificate_count = 0
    for histories in range(2, 9):
        profile = [F(order - 1, 2 * (histories - 1)) for order in range(1, histories + 1)]
        canonical: list[dict[str, Any]] = []
        for order in range(1, histories + 1):
            for subset in combinations(range(histories), order):
                certificate = complete_subset_certificate(histories, subset)
                certificate_count += 1
                if certificate["risk"] != profile[order - 1]:
                    raise ArithmeticError("subfamília extremal com risco inesperado")
                if subset == tuple(range(order)):
                    canonical.append(
                        {
                            "order": order,
                            "subset": subset,
                            "risk": certificate["risk"],
                            "gap": certificate["certificate"]["gap"],
                        }
                    )
        cases.append(
            {
                "histories": histories,
                "profile": profile,
                "global_risk": profile[-1],
                "pairwise_risk": profile[1],
                "critical_order": histories,
                "canonical_certificates": canonical,
            }
        )
    return cases, certificate_count


def power_extremal_cases() -> tuple[list[dict[str, Any]], int]:
    cases: list[dict[str, Any]] = []
    certificate_count = 0
    for power in (1, 2, 3):
        by_size: list[dict[str, Any]] = []
        for histories in range(2, 9):
            profile = [
                F(order - 1, (2**power) * (histories - 1))
                for order in range(1, histories + 1)
            ]
            canonical: list[dict[str, Any]] = []
            for order in range(1, histories + 1):
                for subset in combinations(range(histories), order):
                    certificate = power_subset_certificate(
                        histories,
                        subset,
                        power,
                    )
                    certificate_count += 1
                    if certificate["risk"] != profile[order - 1]:
                        raise ArithmeticError(
                            "subfamília de potência com risco inesperado"
                        )
                    if subset == tuple(range(order)):
                        canonical.append(
                            {
                                "order": order,
                                "risk": certificate["risk"],
                                "gap": certificate["gap"],
                            }
                        )
            by_size.append(
                {
                    "histories": histories,
                    "profile": profile,
                    "global_risk": profile[-1],
                    "critical_order": histories,
                    "canonical_certificates": canonical,
                }
            )
        cases.append(
            {
                "power": power,
                "formula": "O_k=(k-1)/(2^p(n-1))",
                "cases": by_size,
            }
        )
    return cases, certificate_count


def vector_coefficients() -> list[dict[str, Any]]:
    larger_order = 16
    return [
        {
            "action_dimension": dimension,
            "larger_order": larger_order,
            "coefficients": [
                {
                    "order": order,
                    "coefficient": vector_profile_coefficient(
                        order,
                        larger_order,
                        dimension,
                    ),
                }
                for order in range(dimension + 1, larger_order + 1)
            ],
        }
        for dimension in range(1, 5)
    ]


def graph_reduction_audit() -> dict[str, Any]:
    histories = 4
    possible_edges = tuple(combinations(range(histories), 2))
    checked = 0
    maximum_error = 0.0
    for mask in range(1 << len(possible_edges)):
        edges = [
            edge
            for index, edge in enumerate(possible_edges)
            if mask & (1 << index)
        ]
        problem = graph_pair_kernel(histories, edges)
        clique = maximum_clique_size(histories, edges)
        for order in range(2, histories + 1):
            result = profile_milp_value(
                problem["kernel"],
                problem["targets"],
                order,
            )
            threshold = F(order - 1, 2 * (histories - 1))
            has_clique = clique >= order
            reaches = result["value"] >= float(threshold) - 1e-8
            if reaches != has_clique:
                raise ArithmeticError("equivalência CLIQUE--perfil falhou")
            maximum_error = max(
                maximum_error,
                max(0.0, result["value"] - float(threshold)),
            )
            checked += 1
    return {
        "histories": histories,
        "graphs": 1 << len(possible_edges),
        "orders_per_graph": histories - 1,
        "milp_decisions_checked": checked,
        "threshold_equivalence_failures": 0,
        "maximum_numerical_overshoot": maximum_error,
    }


def universal_bound_examples() -> list[dict[str, Any]]:
    problems = {
        "complete_six": complete_pair_kernel(6),
        "triangle_with_tail": graph_pair_kernel(
            5,
            [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)],
        ),
        "path_five": graph_pair_kernel(
            5,
            [(0, 1), (1, 2), (2, 3), (3, 4)],
        ),
    }
    output: list[dict[str, Any]] = []
    for name, problem in problems.items():
        profile = exact_obstruction_profile(
            problem["kernel"],
            problem["targets"],
        )
        risks = [row["risk"] for row in profile["rows"]]
        inequalities = 0
        for order in range(2, len(risks) + 1):
            for larger in range(order, len(risks) + 1):
                if risks[order - 1] < F(order - 1, larger - 1) * risks[larger - 1]:
                    raise ArithmeticError("cota universal violada")
                inequalities += 1
        output.append(
            {
                "name": name,
                "profile": risks,
                "critical_order": profile["critical_order"],
                "inequalities_checked": inequalities,
                "ambiguous_outputs": ambiguous_output_count(
                    problem["kernel"],
                    problem["targets"],
                ),
                "helly_bound": helly_critical_order_bound(
                    problem["kernel"],
                    problem["targets"],
                ),
            }
        )
    return output


def transfer_example() -> dict[str, Any]:
    original_kernel = [
        [F(1, 2), F(1, 2), F(0)],
        [F(1, 2), F(0), F(1, 2)],
        [F(0), F(1, 2), F(1, 2)],
    ]
    modified_kernel = [
        [F(3, 5), F(2, 5), F(0)],
        [F(2, 5), F(0), F(3, 5)],
        [F(0), F(3, 5), F(2, 5)],
    ]
    return fixed_prior_stability_bound(
        original_kernel,
        [F(0), F(0), F(1)],
        modified_kernel,
        [F(0), F(1, 10), F(9, 10)],
        [F(1, 3)] * 3,
    )


def consolidated_extensions() -> dict[str, Any]:
    """Certificados exatos dos resultados estruturais consolidados."""

    ranked_contributions = [(1, F(3, 5)), (2, F(3, 10)), (5, F(1, 10))]
    adaptive = local_rank_profile_bound(7, 15, ranked_contributions)
    ambient = vector_profile_coefficient(7, 15, 5)
    if adaptive != F(1536, 5005) or ambient != F(3, 1001) or adaptive <= ambient:
        raise ArithmeticError("o certificado adaptativo por posto local falhou")

    hyperedges = [
        (vertices, F(2))
        for vertices in combinations(range(5), 3)
    ]
    hypergraph_profile = weighted_hypergraph_density_profile(
        [F(1)] * 5,
        hyperedges,
    )
    if hypergraph_profile != [F(0), F(0), F(2, 3), F(2), F(4)]:
        raise ArithmeticError("o certificado hipergrafico ponderado falhou")

    five = five_history_weighted_profile()
    five_exact = exact_obstruction_profile(five["kernel"], five["targets"])
    five_profile = [row["risk"] for row in five_exact["rows"]]
    if five_profile != five["expected_profile"]:
        raise ArithmeticError("o kernel de cinco historicos nao fechou")

    envelope_kernel = [
        [F(1, 2), F(1, 2), F(0), F(0)],
        [F(1, 2), F(0), F(1, 2), F(0)],
        [F(0), F(1, 3), F(1, 3), F(1, 3)],
        [F(0), F(0), F(1, 2), F(1, 2)],
    ]
    envelope = scalar_profile_graph_envelope(
        envelope_kernel,
        [F(0), F(1), F(3), F(4)],
    )
    if envelope["target_profile"] != envelope["envelope_profile"]:
        raise ArithmeticError("o envelope grafico nao reproduziu o perfil")

    dimension_examples = [
        ([F(0), F(1), F(2), F(3)], 1),
        ([F(0), F(0), F(1), F(3)], 2),
        ([F(0), F(1), F(3), F(4)], 2),
        ([F(0), F(0), F(0), F(1)], 3),
        ([F(0), F(1), F(1), F(1)], 1),
    ]
    dimension_rows = []
    for profile, expected_dimension in dimension_examples:
        dimension = minimum_enlarged_action_dimension(profile)
        realized = [
            vector_extremal_block_envelope(profile, dimension, order)
            for order in range(1, len(profile) + 1)
        ]
        if (
            dimension != expected_dimension
            or not vector_extended_profile_is_admissible(profile, dimension)
            or realized != profile
        ):
            raise ArithmeticError("a realizabilidade vetorial ampliada falhou")
        dimension_rows.append(
            {
                "profile": profile,
                "minimum_enlarged_dimension": dimension,
                "block_envelope": realized,
            }
        )

    rigid = extremal_support_rigidity_certificate(
        4,
        8,
        2,
        [(3, F(2, 5)), (3, F(3, 5))],
    )
    strict = extremal_support_rigidity_certificate(
        4,
        8,
        2,
        [(2, F(1, 5)), (3, F(4, 5))],
    )
    if rigid["strict"] or not strict["strict"]:
        raise ArithmeticError("o certificado de rigidez falhou")

    return {
        "local_rank_bound": {
            "order": 7,
            "larger_order": 15,
            "ranked_contributions": ranked_contributions,
            "ambient_bound": ambient,
            "adaptive_bound": adaptive,
        },
        "weighted_uniform_hypergraph": {
            "uniformity": 3,
            "vertex_weights": [F(1)] * 5,
            "hyperedge_weight": F(2),
            "profile": hypergraph_profile,
        },
        "scalar_graph_envelope": {
            "target_profile": envelope["target_profile"],
            "envelope_profile": envelope["envelope_profile"],
            "graphs": envelope["graphs"],
        },
        "vector_enlarged_realizability": dimension_rows,
        "five_history_realization": {
            "vertex_weights": five["vertex_weights"],
            "edges": five["edges"],
            "targets": five["targets"],
            "kernel": five["kernel"],
            "outputs": len(five["outputs"]),
            "profile": five_profile,
        },
        "equality_rigidity": {
            "full_support_only": rigid,
            "lower_support_strict_improvement": strict,
        },
    }


def main() -> int:
    extremal, certificate_count = extremal_cases()
    power_extremal, power_certificate_count = power_extremal_cases()
    payload = {
        "status": "structural_certificates_complete",
        "universal_bound": {
            "formula": "O_k >= ((k-1)/(ell-1)) O_ell",
            "domain": "2<=k<=ell<=n",
            "pairwise_corollary": "S <= (n-1) O_2",
            "collective_excess_corollary": "Delta_2 <= ((n-2)/(n-1)) S",
            "exact_examples": universal_bound_examples(),
        },
        "sharpness_construction": {
            "formula": "O_k=(k-1)/(2(n-1))",
            "global_risk": "1/2",
            "cases": extremal,
            "all_subfamily_certificates_checked": certificate_count,
        },
        "convex_loss_extension": {
            "scalar_bound": "O_k >= ((k-1)/(ell-1)) O_ell",
            "power_profile": "O_k=(k-1)/(2^p(n-1))",
            "integer_powers_checked": [1, 2, 3],
            "power_cases": power_extremal,
            "all_power_subfamily_certificates_checked": power_certificate_count,
            "vector_bound": (
                "O_k >= C(k-1,d)/C(ell-1,d) O_ell"
            ),
            "vector_coefficients": vector_coefficients(),
            "vector_sharpness_status": "established_by_complete_weighted_hypergraphs",
        },
        "consolidated_extensions": consolidated_extensions(),
        "clique_reduction": graph_reduction_audit(),
        "milp": {
            "variables": "2n+|V|",
            "binary_selectors": "n",
            "status": "numerically_cross_checked_against_exact_rational_profiles",
        },
        "transfer_stability": transfer_example(),
    }
    RESULTS.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(
        json.dumps(serialize(payload), indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    manifest = {
        "status": "structural_artifacts_hashed",
        "files_sha256": {
            str(OUTPUT.relative_to(ROOT)): sha256(OUTPUT),
            "run_structural_certificates.py": sha256(Path(__file__)),
            "structural_theorems.py": sha256(ROOT / "structural_theorems.py"),
            "../teoria/codigo/perfis_minimax/resultados_estruturais.py": sha256(
                THEORY_CODE / "perfis_minimax" / "resultados_estruturais.py"
            ),
        },
    }
    MANIFEST.write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "status": payload["status"],
                "extremal_profiles": len(extremal),
                "subfamily_certificates": certificate_count,
                "power_subfamily_certificates": power_certificate_count,
                "clique_milp_decisions": payload["clique_reduction"][
                    "milp_decisions_checked"
                ],
                "transfer_bound_verified": payload["transfer_stability"][
                    "bound_verified"
                ],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
