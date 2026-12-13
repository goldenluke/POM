"""Codecs exploratórios definidos antes da consulta aos alvos.

A seleção deste módulo usa apenas geometria dos kernels: colisões, massas de
suporte e custo lógico. O alvo é deliberadamente ausente das funções de ranking.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction as F
from itertools import combinations
from math import ceil, log2
from statistics import mean
from typing import Iterable

from .data import Measurement, PatientRecord


MISSING = 255
STATISTIC_CHOICES = (
    ("mean",),
    ("minimum",),
    ("mean", "last"),
    ("mean", "minimum"),
    ("minimum", "maximum"),
)


@dataclass(frozen=True)
class CodecSpec:
    statistics: tuple[str, ...]
    quantization_mm_hg: int
    count_mode: str
    interval_hours: int
    packet_order: str

    @property
    def bins(self) -> int:
        return 24 // self.interval_hours

    @property
    def packet_width(self) -> int:
        return len(self.statistics) + int(self.count_mode != "omit")

    @property
    def nominal_payload_bits(self) -> int:
        count_bits = {"exact": 8, "categorical": 3, "omit": 0}[self.count_mode]
        packet_bits = 8 * len(self.statistics) + count_bits
        metadata = self.bins if self.packet_order == "ordered" else ceil(log2(self.bins + 1))
        return self.bins * packet_bits + metadata

    @property
    def identifier(self) -> str:
        stats = "+".join(self.statistics)
        return (
            f"h{self.interval_hours}:q{self.quantization_mm_hg}:"
            f"{stats}:count-{self.count_mode}:{self.packet_order}"
        )

    def json(self) -> dict[str, object]:
        return {**asdict(self), "identifier": self.identifier, "bins": self.bins, "nominal_payload_bits": self.nominal_payload_bits}

    @staticmethod
    def from_json(payload: dict[str, object]) -> "CodecSpec":
        return CodecSpec(
            statistics=tuple(str(value) for value in payload["statistics"]),  # type: ignore[arg-type]
            quantization_mm_hg=int(payload["quantization_mm_hg"]),
            count_mode=str(payload["count_mode"]),
            interval_hours=int(payload["interval_hours"]),
            packet_order=str(payload["packet_order"]),
        )


@dataclass(frozen=True)
class FlexibleChannel:
    identifier: str
    mode: str
    loss_probability: F

    @staticmethod
    def deterministic() -> "FlexibleChannel":
        return FlexibleChannel("C0_all_packets", "deterministic", F(0))

    @staticmethod
    def independent() -> "FlexibleChannel":
        return FlexibleChannel("C1_independent_p_1_4", "independent", F(1, 4))

    @staticmethod
    def conditioned_nonempty() -> "FlexibleChannel":
        return FlexibleChannel("C1_conditioned_nonempty", "conditioned_nonempty", F(1, 4))

    @staticmethod
    def empty_only(empty_mass: F) -> "FlexibleChannel":
        return FlexibleChannel(f"empty_only_mass_{empty_mass}", "empty_only", empty_mass)


def codec_grid() -> tuple[CodecSpec, ...]:
    """Grade pré-fixada de 300 codecs com custo nominal máximo de 100 bits."""

    output: dict[str, CodecSpec] = {}
    for statistics in STATISTIC_CHOICES:
        for step in (1, 2, 5, 10):
            for count_mode in ("exact", "categorical", "omit"):
                for interval in (6, 12, 24):
                    orders = ("ordered",) if interval == 24 else ("ordered", "unordered")
                    for order in orders:
                        spec = CodecSpec(statistics, step, count_mode, interval, order)
                        if spec.nominal_payload_bits <= 100:
                            output[spec.identifier] = spec
    values = tuple(sorted(output.values(), key=lambda spec: spec.identifier))
    if len(values) != 300:
        raise AssertionError(f"grade deveria conter 300 codecs, recebeu {len(values)}")
    return values


def baseline_codec() -> CodecSpec:
    return CodecSpec(("mean", "last"), 1, "exact", 6, "ordered")


def _statistic(name: str, values: tuple[Measurement, ...]) -> F:
    ordered = tuple(sorted(values))
    raw = [value.value for value in ordered]
    if name == "mean":
        return sum(raw, F(0)) / len(raw)
    if name == "minimum":
        return min(raw)
    if name == "maximum":
        return max(raw)
    if name == "last":
        return ordered[-1].value
    raise ValueError(f"estatística não implementada: {name}")


def _quantize(value: F, step: int) -> int:
    scaled = value / step
    rounded = (scaled.numerator * 2 + scaled.denominator) // (2 * scaled.denominator)
    return min(254, max(0, rounded))


def _count(value: int, mode: str) -> tuple[int, ...]:
    if mode == "omit":
        return ()
    if mode == "exact":
        return (min(254, value),)
    if mode == "categorical":
        boundaries = (1, 3, 7, 15, 31, 63)
        return (next((index for index, upper in enumerate(boundaries) if value <= upper), 6),)
    raise ValueError(f"modo de contagem desconhecido: {mode}")


def _bins(record: PatientRecord, spec: CodecSpec) -> tuple[tuple[Measurement, ...], ...]:
    grouped: list[list[Measurement]] = [[] for _ in range(spec.bins)]
    width = spec.interval_hours * 3600
    for value in record.measurements:
        grouped[min(spec.bins - 1, value.second // width)].append(value)
    if any(not values for values in grouped):
        raise ValueError("registro sem cobertura no codec solicitado")
    return tuple(tuple(values) for values in grouped)


def packets(record: PatientRecord, spec: CodecSpec) -> tuple[tuple[int, ...], ...]:
    output = []
    for values in _bins(record, spec):
        packet = tuple(_quantize(_statistic(name, values), spec.quantization_mm_hg) for name in spec.statistics)
        output.append(packet + _count(len(values), spec.count_mode))
    return tuple(output)


def _state(packet_values: tuple[tuple[int, ...], ...], spec: CodecSpec, mask: int) -> tuple[int, ...]:
    if spec.packet_order == "ordered":
        state = [mask]
        for position, packet in enumerate(packet_values):
            state.extend(packet if mask & (1 << position) else (MISSING,) * spec.packet_width)
        return tuple(state)
    received = sorted(packet for position, packet in enumerate(packet_values) if mask & (1 << position))
    return (16 + len(received), *(value for packet in received for value in packet))


def state_for_mask(record: PatientRecord, spec: CodecSpec, mask: int) -> tuple[int, ...]:
    """Codifica um registro sob uma máscara explicitamente fornecida.

    Esta função é a interface usada por canais empíricos. A máscara precisa
    pertencer ao número de pacotes definido pelo codec; nenhuma hipótese de
    independência entre perdas é introduzida aqui.
    """

    if mask < 0 or mask >= 1 << spec.bins:
        raise ValueError("máscara fora do domínio do codec")
    return _state(packets(record, spec), spec, mask)


def is_empty_state(state: tuple[int, ...]) -> bool:
    return state[0] in {0, 16}


def received_packet_count(state: tuple[int, ...], spec: CodecSpec) -> int:
    return state[0].bit_count() if spec.packet_order == "ordered" else state[0] - 16


def observable_distribution(
    record: PatientRecord,
    spec: CodecSpec,
    channel: FlexibleChannel,
) -> dict[tuple[int, ...], F]:
    packet_values = packets(record, spec)
    full_mask = (1 << spec.bins) - 1
    if channel.mode == "deterministic":
        return {_state(packet_values, spec, full_mask): F(1)}
    if channel.mode == "empty_only":
        return {
            _state(packet_values, spec, 0): channel.loss_probability,
            _state(packet_values, spec, full_mask): 1 - channel.loss_probability,
        }
    if channel.mode not in {"independent", "conditioned_nonempty"}:
        raise ValueError(f"canal desconhecido: {channel.mode}")
    p = channel.loss_probability
    normalizer = 1 - p**spec.bins if channel.mode == "conditioned_nonempty" else F(1)
    masses: dict[tuple[int, ...], F] = {}
    for mask in range(1 << spec.bins):
        if channel.mode == "conditioned_nonempty" and mask == 0:
            continue
        received = mask.bit_count()
        probability = (1 - p) ** received * p ** (spec.bins - received) / normalizer
        state = _state(packet_values, spec, mask)
        masses[state] = masses.get(state, F(0)) + probability
    if sum(masses.values(), F(0)) != 1:
        raise ArithmeticError("distribuição flexível não normalizada")
    return masses


def build_kernel(
    records: Iterable[PatientRecord],
    spec: CodecSpec,
    channel: FlexibleChannel,
) -> tuple[list[list[F]], tuple[tuple[int, ...], ...]]:
    distributions = [observable_distribution(record, spec, channel) for record in records]
    alphabet = tuple(sorted({state for distribution in distributions for state in distribution}))
    kernel = [[distribution.get(state, F(0)) for state in alphabet] for distribution in distributions]
    if any(sum(row, F(0)) != 1 for row in kernel):
        raise ArithmeticError("kernel flexível inválido")
    return kernel, alphabet


def geometry_metrics(
    records: Iterable[PatientRecord],
    spec: CodecSpec,
    channel: FlexibleChannel | None = None,
) -> dict[str, float | int | str]:
    values = tuple(records)
    channel = FlexibleChannel.independent() if channel is None else channel
    kernel, alphabet = build_kernel(values, spec, channel)
    n = len(kernel)
    support_sizes = [sum(row[column] > 0 for row in kernel) for column in range(len(alphabet))]
    empty = [is_empty_state(state) for state in alphabet]
    partial_columns = [
        column for column, size in enumerate(support_sizes)
        if 2 <= size < n and not empty[column]
    ]
    partial_columns_by_count = {
        count: [
            column for column in partial_columns
            if received_packet_count(alphabet[column], spec) == count
        ]
        for count in range(1, spec.bins + 1)
    }
    common_nonempty_columns = [
        column for column, size in enumerate(support_sizes)
        if size == n and not empty[column]
    ]
    exclusive_columns = [column for column, size in enumerate(support_sizes) if size == 1]
    partial_mass = [sum(row[column] for column in partial_columns) for row in kernel]
    common_nonempty_mass = [sum(row[column] for column in common_nonempty_columns) for row in kernel]
    exclusive_mass = [sum(row[column] for column in exclusive_columns) for row in kernel]
    pair_partial_overlap = [
        sum((min(kernel[left][column], kernel[right][column]) for column in partial_columns), F(0))
        for left, right in combinations(range(n), 2)
    ]
    deterministic_kernel, deterministic_alphabet = build_kernel(values, spec, FlexibleChannel.deterministic())
    del deterministic_kernel
    output: dict[str, float | int | str] = {
        "codec": spec.identifier,
        "payload_bits": spec.nominal_payload_bits,
        "states": len(alphabet),
        "partial_shared_states": len(partial_columns),
        "common_nonempty_states": len(common_nonempty_columns),
        "partial_mass_mean": mean(map(float, partial_mass)),
        "common_nonempty_mass_mean": mean(map(float, common_nonempty_mass)),
        "exclusive_mass_mean": mean(map(float, exclusive_mass)),
        "pair_partial_overlap_mean": mean(map(float, pair_partial_overlap)),
        "deterministic_distinct_fraction": len(deterministic_alphabet) / n,
    }
    for count, columns in partial_columns_by_count.items():
        masses = [sum(row[column] for column in columns) for row in kernel]
        output[f"partial_states_received_{count}"] = len(columns)
        output[f"partial_mass_received_{count}"] = mean(map(float, masses))
    return output


def aggregate_geometry(rows: list[dict[str, float | int | str]]) -> dict[str, float | int | str]:
    if not rows:
        raise ValueError("nenhuma geometria para agregar")
    numeric = (
        "states",
        "partial_shared_states",
        "common_nonempty_states",
        "partial_mass_mean",
        "common_nonempty_mass_mean",
        "exclusive_mass_mean",
        "pair_partial_overlap_mean",
        "deterministic_distinct_fraction",
        "partial_states_received_1",
        "partial_states_received_2",
        "partial_states_received_3",
        "partial_states_received_4",
        "partial_mass_received_1",
        "partial_mass_received_2",
        "partial_mass_received_3",
        "partial_mass_received_4",
    )
    return {
        "codec": rows[0]["codec"],
        "payload_bits": rows[0]["payload_bits"],
        "blocks": len(rows),
        **{key: mean(float(row[key]) for row in rows) for key in numeric},
    }


def geometry_rank_key(row: dict[str, float | int | str]) -> tuple[float | str, ...]:
    """Ranking congelado: sobreposição parcial, não colapso e menor custo."""

    return (
        -float(row["partial_mass_mean"]),
        -float(row["pair_partial_overlap_mean"]),
        -float(row["partial_shared_states"]),
        float(row["exclusive_mass_mean"]),
        -float(row["deterministic_distinct_fraction"]),
        float(row["payload_bits"]),
        str(row["codec"]),
    )


def geometry_eligible(row: dict[str, float | int | str]) -> bool:
    """Evita selecionar representação totalmente colapsada ou sem sobreposição."""

    return (
        float(row["partial_mass_mean"]) > 0
        and float(row["deterministic_distinct_fraction"]) >= 0.25
        and float(row["deterministic_distinct_fraction"]) <= 0.95
        and int(row["payload_bits"]) <= 100
    )
