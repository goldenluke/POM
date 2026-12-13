"""Codecs de custo lógico constante e canais de disponibilidade racionais."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations

from .data import Measurement, PatientRecord


STATISTICS = ("mean", "median", "minimum", "maximum", "last")
MISSING_CODE = 255


@dataclass(frozen=True)
class RepresentationConfig:
    identifier: str
    pairs: tuple[tuple[str, str], ...]
    nominal_payload_bits: int = 100


@dataclass(frozen=True)
class Channel:
    identifier: str
    mode: str
    loss_probability: F = F(0)

    @staticmethod
    def c0() -> "Channel":
        return Channel("C0_all_packets", "deterministic", F(0))

    @staticmethod
    def c1() -> "Channel":
        return Channel("C1_independent_p_1_4", "independent", F(1, 4))

    @staticmethod
    def independent(loss_probability: F) -> "Channel":
        return Channel(f"independent_p_{loss_probability}", "independent", loss_probability)

    @staticmethod
    def nonempty_c1() -> "Channel":
        return Channel("C1_conditioned_nonempty", "conditioned_nonempty", F(1, 4))

    @staticmethod
    def empty_only_control() -> "Channel":
        return Channel("empty_only_overlap_mass_1_256", "empty_only", F(1, 256))


def _canonical_pair(left: str, right: str) -> tuple[str, str]:
    order = {name: index for index, name in enumerate(STATISTICS)}
    return (left, right) if order[left] < order[right] else (right, left)


def _pair_label(pair: tuple[str, str]) -> str:
    return f"{pair[0]}+{pair[1]}"


def representation_library() -> tuple[RepresentationConfig, ...]:
    """As dez duplas globais e 36 alterações locais, sem duplicatas."""

    pairs = tuple(combinations(STATISTICS, 2))
    conventional = _canonical_pair("mean", "last")
    configs: dict[tuple[tuple[str, str], ...], RepresentationConfig] = {}
    for pair in pairs:
        canonical = _canonical_pair(*pair)
        layout = (canonical,) * 4
        configs[layout] = RepresentationConfig(f"global:{_pair_label(canonical)}", layout)
    for position in range(4):
        for pair in pairs:
            canonical = _canonical_pair(*pair)
            if canonical == conventional:
                continue
            layout = [conventional] * 4
            layout[position] = canonical
            key = tuple(layout)
            configs[key] = RepresentationConfig(
                f"local:q{position + 1}:{_pair_label(canonical)}", key
            )
    output = sorted(configs.values(), key=lambda config: config.identifier)
    if len(output) != 46:
        raise AssertionError(f"biblioteca deveria ter 46 configurações, recebeu {len(output)}")
    return tuple(output)


def conventional_config() -> RepresentationConfig:
    pair = _canonical_pair("mean", "last")
    return RepresentationConfig("G0_conventional:mean+last", (pair,) * 4)


def clinical_reference_config() -> RepresentationConfig:
    pair = _canonical_pair("mean", "minimum")
    return RepresentationConfig("G1_clinical_reference:mean+minimum", (pair,) * 4)


def _statistic(name: str, values: tuple[Measurement, ...]) -> F:
    ordered = tuple(sorted(values))
    raw = [measurement.value for measurement in ordered]
    if not raw:
        raise ValueError("intervalo sem observações")
    if name == "mean":
        return sum(raw, F(0)) / len(raw)
    if name == "median":
        middle = len(raw) // 2
        sorted_values = sorted(raw)
        return sorted_values[middle] if len(raw) % 2 else (sorted_values[middle - 1] + sorted_values[middle]) / 2
    if name == "minimum":
        return min(raw)
    if name == "maximum":
        return max(raw)
    if name == "last":
        return ordered[-1].value
    raise ValueError(f"estatística desconhecida: {name}")


def quantize_mm_hg(value: F) -> int:
    """Arredondamento para o inteiro mais próximo, empate para cima."""

    if value < 0:
        raise ValueError("PAM negativa fora do contrato")
    rounded = (value.numerator * 2 + value.denominator) // (2 * value.denominator)
    return min(254, max(0, rounded))


def packets(record: PatientRecord, config: RepresentationConfig) -> tuple[tuple[int, int, int], ...]:
    output = []
    for values, pair in zip(record.bins, config.pairs):
        if not values:
            raise ValueError("histórico não satisfaz a cobertura dos quatro intervalos")
        left = quantize_mm_hg(_statistic(pair[0], values))
        right = quantize_mm_hg(_statistic(pair[1], values))
        output.append((left, right, min(255, len(values))))
    return tuple(output)


def _state(packet_values: tuple[tuple[int, int, int], ...], mask: int) -> tuple[int, ...]:
    flattened: list[int] = [mask]
    for position, packet in enumerate(packet_values):
        flattened.extend(packet if mask & (1 << position) else (MISSING_CODE,) * 3)
    return tuple(flattened)


def observable_distribution(
    record: PatientRecord,
    config: RepresentationConfig,
    channel: Channel,
) -> dict[tuple[int, ...], F]:
    packet_values = packets(record, config)
    masses: Counter[tuple[int, ...]] = Counter()
    if channel.mode == "deterministic":
        return {_state(packet_values, 15): F(1)}
    if channel.mode == "empty_only":
        masses[_state(packet_values, 0)] += channel.loss_probability
        masses[_state(packet_values, 15)] += 1 - channel.loss_probability
    elif channel.mode in {"independent", "conditioned_nonempty"}:
        p = channel.loss_probability
        if not F(0) <= p <= F(1):
            raise ValueError("probabilidade de perda fora de [0,1]")
        normalizer = F(1) - p**4 if channel.mode == "conditioned_nonempty" else F(1)
        if normalizer == 0:
            raise ValueError("canal condicionado sem massa não vazia")
        for mask in range(16):
            if channel.mode == "conditioned_nonempty" and mask == 0:
                continue
            received = mask.bit_count()
            probability = (1 - p) ** received * p ** (4 - received) / normalizer
            masses[_state(packet_values, mask)] += probability
    else:
        raise ValueError(f"modo de canal desconhecido: {channel.mode}")
    distribution = dict(masses)
    if sum(distribution.values(), F(0)) != 1:
        raise ArithmeticError("distribuição observável não soma um")
    return distribution


def build_kernel(
    records: tuple[PatientRecord, ...] | list[PatientRecord],
    config: RepresentationConfig,
    channel: Channel,
) -> tuple[list[list[F]], tuple[tuple[int, ...], ...], list[dict[tuple[int, ...], F]]]:
    distributions = [observable_distribution(record, config, channel) for record in records]
    alphabet = tuple(sorted({state for distribution in distributions for state in distribution}))
    kernel = [[distribution.get(state, F(0)) for state in alphabet] for distribution in distributions]
    if any(sum(row, F(0)) != 1 or any(value < 0 for value in row) for row in kernel):
        raise ArithmeticError("kernel inválido")
    return kernel, alphabet, distributions


def state_features(state: tuple[int, ...]) -> list[float]:
    """Expansão numérica sem informação adicional para modelos tabulares."""

    mask = state[0]
    values = [0.0 if value == MISSING_CODE else value / 255.0 for value in state[1:]]
    mask_bits = [float(bool(mask & (1 << position))) for position in range(4)]
    return values + mask_bits
