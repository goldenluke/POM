"""Núcleo exato da análise VitalDB sob orçamento de bits."""

from __future__ import annotations

import hashlib
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from typing import Any, Sequence

from pom_audit.general_kernel import verify_solver_result
from pom_audit.minimax import solve_kernel


@dataclass(frozen=True)
class LongitudinalRecord:
    subjectid: str
    caseid: str
    minutes: tuple[F | None, ...]
    target: F
    coverage: F


def median_fraction(values: Sequence[F]) -> F:
    if not values:
        raise ValueError("mediana de sequência vazia")
    ordered = sorted(values)
    middle = len(ordered) // 2
    if len(ordered) % 2:
        return ordered[middle]
    return (ordered[middle - 1] + ordered[middle]) / 2


def round_half_up(value: F) -> int:
    if value < 0:
        raise ValueError("round_half_up espera valor não negativo")
    return (2 * value.numerator + value.denominator) // (2 * value.denominator)


def quantize_map(value: F | None, bits: int, low: F = F(20), high: F = F(160)) -> int:
    if bits not in (1, 2):
        raise ValueError("pacote retido deve usar um ou dois bits")
    if value is None:
        return 0
    clipped = min(high, max(low, value))
    numeric_codes = 2**bits - 1
    if numeric_codes == 1:
        return 1
    grid_index = round_half_up(
        (clipped - low) * (numeric_codes - 1) / (high - low)
    )
    return 1 + grid_index


def valid_allocations(
    packet_count: int = 8,
    total_bits: int = 8,
    allowed: tuple[int, ...] = (0, 1, 2),
) -> list[tuple[int, ...]]:
    return [
        tuple(allocation)
        for allocation in product(allowed, repeat=packet_count)
        if sum(allocation) == total_bits
    ]


def validate_allocation(allocation: Sequence[int]) -> tuple[int, ...]:
    normalized = tuple(int(bits) for bits in allocation)
    if len(normalized) != 8 or any(bits not in (0, 1, 2) for bits in normalized):
        raise ValueError("alocação deve ter oito entradas em {0,1,2}")
    if sum(normalized) != 8:
        raise ValueError("alocação deve somar oito bits")
    return normalized


def phase_state(
    record: LongitudinalRecord,
    allocation: Sequence[int],
    phase: int,
) -> tuple[int, ...]:
    normalized = validate_allocation(allocation)
    if not 0 <= phase < 30 or len(record.minutes) != 240:
        raise ValueError("fase ou trajetória inválida")
    return tuple(
        quantize_map(record.minutes[packet * 30 + phase], bits)
        for packet, bits in enumerate(normalized)
        if bits > 0
    )


def packet_distribution(
    record: LongitudinalRecord,
    bits: int,
    packet: int,
) -> Counter[int]:
    if not 0 <= packet < 8:
        raise ValueError("pacote inválido")
    if bits == 0:
        return Counter({0: 30})
    return Counter(
        quantize_map(record.minutes[packet * 30 + phase], bits)
        for phase in range(30)
    )


def build_kernel(
    records: Sequence[LongitudinalRecord],
    allocation: Sequence[int],
) -> tuple[list[list[F]], tuple[tuple[int, ...], ...]]:
    if not records:
        raise ValueError("bloco vazio")
    normalized = validate_allocation(allocation)
    distributions = [
        Counter(phase_state(record, normalized, phase) for phase in range(30))
        for record in records
    ]
    alphabet = tuple(sorted({state for distribution in distributions for state in distribution}))
    position = {state: index for index, state in enumerate(alphabet)}
    kernel: list[list[F]] = []
    for distribution in distributions:
        row = [F(0)] * len(alphabet)
        for state, count in distribution.items():
            row[position[state]] = F(count, 30)
        if sum(row, F(0)) != 1:
            raise ArithmeticError("linha do kernel não normalizada")
        kernel.append(row)
    return kernel, alphabet


def evaluate_block(
    records: Sequence[LongitudinalRecord],
    allocation: Sequence[int],
    scale: F = F(1, 20),
) -> dict[str, Any]:
    kernel, alphabet = build_kernel(records, allocation)
    targets = [record.target for record in records]
    scales = [scale] * len(records)
    result = solve_kernel(kernel, targets, scales)
    certificate = verify_solver_result(kernel, targets, result, scales)
    if not certificate["optimal"]:
        raise ArithmeticError(f"bloco sem certificado exato: gap {certificate['gap']}")
    return {
        "risk": certificate["lower"],
        "prior": list(certificate["dual"]["prior"]),
        "decoder": list(certificate["primal"]["decoder"]),
        "prior_support": list(certificate["prior_support"]),
        "states": len(alphabet),
        "alphabet": alphabet,
        "kernel": kernel,
        "targets": targets,
        "scales": scales,
        "certificate": certificate,
    }


def evaluate_allocation(
    blocks: Sequence[Sequence[LongitudinalRecord]],
    allocation: Sequence[int],
    scale: F = F(1, 20),
) -> dict[str, Any]:
    normalized = validate_allocation(allocation)
    block_results = [
        evaluate_block(block, normalized, scale)
        for block in blocks
    ]
    risks = [result["risk"] for result in block_results]
    return {
        "allocation": normalized,
        "mean_risk": sum(risks, F(0)) / len(risks),
        "max_risk": max(risks),
        "zero_risk_blocks": sum(risk == 0 for risk in risks),
        "mean_states": F(sum(result["states"] for result in block_results), len(block_results)),
        "block_results": block_results,
    }


def overlap_mass(left: Counter[int], right: Counter[int]) -> F:
    return sum(
        (F(min(left[code], right[code]), 30) for code in left.keys() | right.keys()),
        F(0),
    )


def conflict_scores(
    blocks: Sequence[Sequence[LongitudinalRecord]],
    evaluation: dict[str, Any],
    scale: F = F(1, 20),
) -> tuple[F, ...]:
    allocation = evaluation["allocation"]
    scores = [F(0)] * 8
    for records, block_result in zip(blocks, evaluation["block_results"]):
        prior = block_result["prior"]
        for packet in range(8):
            distributions = [
                packet_distribution(record, allocation[packet], packet)
                for record in records
            ]
            for left in range(len(records)):
                for right in range(left + 1, len(records)):
                    contrast = (
                        abs(records[left].target - records[right].target)
                        / (scale + scale)
                    )
                    scores[packet] += (
                        prior[left]
                        * prior[right]
                        * contrast
                        * overlap_mass(distributions[left], distributions[right])
                    )
    return tuple(scores)


def block_order_key(subjectid: str, salt: str) -> str:
    return hashlib.sha256(f"{salt}:{subjectid}".encode("utf-8")).hexdigest()


def coverage_weighted_allocation(records: Sequence[LongitudinalRecord]) -> tuple[int, ...]:
    if not records:
        raise ValueError("nenhum registro")
    packet_coverage = [
        F(
            sum(
                record.minutes[packet * 30 + phase] is not None
                for record in records
                for phase in range(30)
            ),
            30 * len(records),
        )
        for packet in range(8)
    ]
    total = sum(packet_coverage, F(0))
    target_shares = (
        [coverage / total for coverage in packet_coverage]
        if total
        else [F(1, 8)] * 8
    )
    candidates = valid_allocations()
    return min(
        candidates,
        key=lambda allocation: (
            sum(
                (F(bits, 8) - target_share) ** 2
                for bits, target_share in zip(allocation, target_shares)
            ),
            allocation,
        ),
    )
