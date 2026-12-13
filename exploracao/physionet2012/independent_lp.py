#!/usr/bin/env python3
"""Verificação independente do risco minimax por programação linear.

Este módulo não importa ``EMAR_SB_v4`` nem usa o seu solucionador. O kernel é
construído a partir dos mesmos registros e estados quantizados, mas cada risco é
resolvido diretamente por ``scipy.optimize.linprog``/HiGHS.
"""

from __future__ import annotations

import argparse
import json
import sys
from itertools import combinations
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.loader import load_training_set
from src.physionet2009_adapter import PARAMETERS as PARAMETERS_2009
from src.physionet2009_adapter import QUANTIZATION as QUANTIZATION_2009
from src.physionet2009_adapter import load_physionet2009_records
from src.physionet2015_adapter import PARAMETERS as PARAMETERS_2015
from src.physionet2015_adapter import QUANTIZATION as QUANTIZATION_2015
from src.physionet2015_adapter import load_physionet2015_records
from src.physionet2019_adapter import load_physionet2019_records
from src.validation import DEFAULT_PARAMETERS, DEFAULT_QUANTIZATION, _make_blocks, _window, build_empirical_kernel


def lp_risk(kernel: list[list[object]], targets: list[int]) -> float:
    """Resolve min_a max_i sum_v K_i(v)|a_v-g_i| para g_i em {0,1}."""
    n = len(targets)
    m = len(kernel[0])
    objective = np.zeros(m + 1)
    objective[-1] = 1.0
    matrix = []
    rhs = []
    for row, target in zip(kernel, targets):
        coefficients = np.asarray([float(value) for value in row], dtype=float)
        if target == 0:
            # sum K a - t <= 0
            matrix.append(np.r_[coefficients, -1.0])
            rhs.append(0.0)
        elif target == 1:
            # sum K (1-a) - t <= 0, with sum K = 1
            matrix.append(np.r_[-coefficients, -1.0])
            rhs.append(-1.0)
        else:
            raise ValueError("o verificador independente exige alvos binários")
    result = linprog(
        objective,
        A_ub=np.asarray(matrix),
        b_ub=np.asarray(rhs),
        bounds=[(0.0, 1.0)] * m + [(0.0, None)],
        method="highs",
    )
    if not result.success:
        raise RuntimeError(f"HiGHS falhou: {result.message}")
    return float(result.fun)


def geometric_binary_risk(kernel: list[list[object]], targets: list[int]) -> dict[str, object]:
    """Resolve a forma dual max_pi sum_v min(P_pi(v), Q_pi(v))."""
    n = len(targets)
    if n == 0 or len(kernel) != n or any(target not in (0, 1) for target in targets):
        raise ValueError("kernel e alvos binários incompatíveis")
    m = len(kernel[0])
    matrix_kernel = np.asarray([[float(value) for value in row] for row in kernel], dtype=float)
    if matrix_kernel.shape != (n, m):
        raise ValueError("linhas do kernel com dimensões diferentes")
    objective = np.r_[np.zeros(n), -np.ones(m)]
    inequalities = []
    rhs = []
    for state in range(m):
        # z_v <= P_pi(v)
        row_zero = np.zeros(n + m)
        row_zero[:n] = -matrix_kernel[:, state] * (np.asarray(targets) == 0)
        row_zero[n + state] = 1.0
        inequalities.append(row_zero)
        rhs.append(0.0)
        # z_v <= Q_pi(v)
        row_one = np.zeros(n + m)
        row_one[:n] = -matrix_kernel[:, state] * (np.asarray(targets) == 1)
        row_one[n + state] = 1.0
        inequalities.append(row_one)
        rhs.append(0.0)
    equality = np.r_[np.ones(n), np.zeros(m)].reshape(1, -1)
    result = linprog(
        objective,
        A_ub=np.asarray(inequalities),
        b_ub=np.asarray(rhs),
        A_eq=equality,
        b_eq=np.asarray([1.0]),
        bounds=[(0.0, 1.0)] * n + [(0.0, None)] * m,
        method="highs",
    )
    if not result.success:
        raise RuntimeError(f"HiGHS falhou na forma geométrica: {result.message}")
    weights = result.x[:n]
    p_measure = np.zeros(m)
    q_measure = np.zeros(m)
    for index, target in enumerate(targets):
        if target == 0:
            p_measure += weights[index] * matrix_kernel[index]
        else:
            q_measure += weights[index] * matrix_kernel[index]
    overlap = -float(result.fun)
    l1_value = float(np.abs(p_measure - q_measure).sum())
    return {
        "risk": overlap,
        "weights": weights.tolist(),
        "p_measure": p_measure.tolist(),
        "q_measure": q_measure.tolist(),
        "l1_distance": l1_value,
        "risk_from_l1": 0.5 * (1.0 - l1_value),
    }


def classify(global_risk: float, pair_risks: list[float], tolerance: float = 1e-10) -> str:
    delta = global_risk - max(pair_risks)
    if delta > tolerance:
        return "collective_excess_certified"
    # A point-valued LP result has no interval gap.  Values within tolerance
    # of zero are therefore reported as no excess, matching the exact
    # comparison used by the rational certificate.
    return "no_collective_excess_certified"


def verify(
    data_root: Path,
    outcomes: Path,
    n_blocks: int = 100,
    block_size: int = 8,
    seed: int = 20261210,
    sampling_scheme: str = "legacy_balanced",
) -> dict[str, object]:
    records = load_training_set(data_root, outcomes)
    return verify_records(records, n_blocks, block_size, seed, sampling_scheme)


def verify_records(
    records: list,
    n_blocks: int = 100,
    block_size: int = 8,
    seed: int = 20261210,
    sampling_scheme: str = "legacy_balanced",
    input_hours: float = 24.0,
    parameters: tuple[str, ...] = DEFAULT_PARAMETERS,
    quantization: dict[str, float] = DEFAULT_QUANTIZATION,
) -> dict[str, object]:
    """Resolve independentemente os riscos de registros já adaptados."""
    eligible = [record for record in records if _window(record, input_hours, parameters)]
    blocks, sampling = _make_blocks(eligible, n_blocks, block_size, seed, sampling_scheme)
    independent = {"uniform_observation": [], "last_observation": []}
    for block in blocks:
        for mode in independent:
            kernel, _, metadata = build_empirical_kernel(
                block, mode, input_hours=input_hours, parameters=parameters, quantization=quantization,
            )
            usable = metadata["records"]
            targets = [record.outcome for record in usable]
            record_ids = [record.record_id for record in usable]
            global_risk = lp_risk(kernel, targets)
            pair_risks = [
                lp_risk([kernel[left], kernel[right]], [targets[left], targets[right]])
                for left, right in combinations(range(len(targets)), 2)
            ]
            independent[mode].append({
                "record_ids": record_ids,
                "outcomes": targets,
                "global": global_risk,
                "pair_max": max(pair_risks),
                "delta": global_risk - max(pair_risks),
                "status": classify(global_risk, pair_risks),
            })
    return {
        "solver": "scipy.optimize.linprog(method='highs')",
        "does_not_import_project_solver": True,
        "records_available": len(records),
        "records_eligible": len(eligible),
        "protocol": {"n_blocks": n_blocks, "block_size": block_size, "seed": seed, "sampling_scheme": sampling_scheme, "input_hours": input_hours, "parameters": list(parameters), "quantization": quantization, **sampling},
        "modes": {
            mode: {
                "blocks": len(rows),
                "status_counts": {status: sum(row["status"] == status for row in rows) for status in ("collective_excess_certified", "no_collective_excess_certified", "inconclusive_between_bounds")},
                "median_delta": float(np.median([row["delta"] for row in rows])),
                "rows": rows,
            }
            for mode, rows in independent.items()
        },
    }


def compare_with_reference(independent: dict[str, object], reference_path: Path) -> dict[str, object]:
    """Compara apenas saídas persistidas; não executa o solucionador de referência."""
    reference = json.loads(reference_path.read_text(encoding="utf-8"))
    comparisons: dict[str, object] = {}
    for mode, entry in independent["modes"].items():
        reference_rows = reference["modes"][mode]["blocks"]
        independent_rows = entry["rows"]
        if len(reference_rows) != len(independent_rows):
            raise ValueError(
                f"quantidade de blocos divergente em {mode}: "
                f"referência={len(reference_rows)}, independente={len(independent_rows)}"
            )
        for index, (row, result) in enumerate(zip(reference_rows, independent_rows)):
            if row["record_ids"] != result["record_ids"]:
                raise ValueError(f"IDs divergentes no bloco {index} de {mode}")
            if row["outcomes"] != result["outcomes"]:
                raise ValueError(f"alvos divergentes no bloco {index} de {mode}")
        global_diffs = [abs(row["global"]["lower"] - result["global"]) for row, result in zip(reference_rows, independent_rows)]
        pair_diffs = [abs(row["pair_max_upper"]["upper"] - result["pair_max"]) for row, result in zip(reference_rows, independent_rows)]
        delta_diffs = [abs(float(Fraction(row["delta_lower_exact"])) - result["delta"]) for row, result in zip(reference_rows, independent_rows)]
        comparisons[mode] = {
            "max_global_difference": max(global_diffs, default=0.0),
            "max_pair_upper_difference": max(pair_diffs, default=0.0),
            "max_delta_difference": max(delta_diffs, default=0.0),
            "block_identity_matches": True,
            "classification_divergences": sum(row["collective_status"] != result["status"] for row, result in zip(reference_rows, independent_rows)),
        }
    return comparisons


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--input-format", choices=("challenge2009", "challenge2012", "challenge2015", "challenge2019"), default="challenge2012")
    parser.add_argument("--data-root", type=Path, required=True)
    parser.add_argument("--outcomes", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--blocks", type=int, default=100)
    parser.add_argument("--block-size", type=int, default=8)
    parser.add_argument("--seed", type=int, default=20261210)
    parser.add_argument("--sampling-scheme", default="legacy_balanced")
    parser.add_argument("--reference-results", type=Path, help="JSON do solucionador principal para comparação das saídas")
    args = parser.parse_args()
    if args.input_format == "challenge2012":
        if args.outcomes is None:
            parser.error("--outcomes é obrigatório para challenge2012")
        result = verify(args.data_root, args.outcomes, args.blocks, args.block_size, args.seed, args.sampling_scheme)
    elif args.input_format == "challenge2019":
        records, adapter = load_physionet2019_records(args.data_root, input_hours=24.0)
        result = verify_records(records, args.blocks, args.block_size, args.seed, args.sampling_scheme)
        result["adapter"] = adapter
    elif args.input_format == "challenge2009":
        records, adapter = load_physionet2009_records(args.data_root)
        result = verify_records(
            records, args.blocks, args.block_size, args.seed, args.sampling_scheme,
            input_hours=10.0, parameters=PARAMETERS_2009, quantization=QUANTIZATION_2009,
        )
        result["adapter"] = adapter
    else:
        records, adapter = load_physionet2015_records(args.data_root)
        result = verify_records(
            records, args.blocks, args.block_size, args.seed, args.sampling_scheme,
            input_hours=5.0 / 60.0, parameters=PARAMETERS_2015, quantization=QUANTIZATION_2015,
        )
        result["adapter"] = adapter
    if args.reference_results:
        result["comparison_with_reference"] = compare_with_reference(result, args.reference_results)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    output = {mode: {key: value for key, value in entry.items() if key != "rows"} for mode, entry in result["modes"].items()}
    if "comparison_with_reference" in result:
        output["comparison_with_reference"] = result["comparison_with_reference"]
    print(json.dumps(output, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
