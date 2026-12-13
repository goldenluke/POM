"""Canal de perda de pacotes calibrado por horários observados de armazenamento.

O módulo não interpreta ``storetime`` como visibilidade clínica perfeita. Ele o
usa como proxy operacional explícita para estimar quando um pacote de seis horas
estaria completamente reconstruível. A estimação do canal não consulta alvos.
"""

from __future__ import annotations

import csv
import gzip
from collections import Counter
from dataclasses import dataclass
from datetime import datetime
from fractions import Fraction as F
from pathlib import Path
from statistics import mean, median
from typing import Iterable

from .data import BIN_SECONDS, PatientRecord, load_mimic_demo
from .exploratory_codecs import CodecSpec, state_for_mask


@dataclass(frozen=True)
class AvailabilityRecord:
    """Histórico acompanhado do instante de completude de cada pacote."""

    record: PatientRecord
    packet_completion_seconds: tuple[int | None, ...]
    event_delays_seconds: tuple[int, ...]

    def mask(self, grace_minutes: int) -> int:
        if grace_minutes < 0:
            raise ValueError("a tolerância de disponibilidade deve ser não negativa")
        grace_seconds = grace_minutes * 60
        value = 0
        for packet, completion in enumerate(self.packet_completion_seconds):
            deadline = (packet + 1) * BIN_SECONDS + grace_seconds
            if completion is not None and completion <= deadline:
                value |= 1 << packet
        return value


@dataclass(frozen=True)
class AvailabilityCohort:
    records: tuple[AvailabilityRecord, ...]
    flow: dict[str, int | str]
    contract: dict[str, int | str | bool]


def load_mimic_availability(
    root: str | Path,
    minimum_measurements: int = 8,
    plausible_min: int = 20,
    plausible_max: int = 200,
) -> AvailabilityCohort:
    """Carrega históricos e completa cada evento com seu ``storetime``.

    A elegibilidade usa ``charttime`` nas primeiras 24 horas e não elimina
    eventos armazenados depois do horizonte. Isso é necessário para observar o
    atraso, em vez de condicioná-lo previamente a um corte de disponibilidade.
    """

    base = Path(root)
    cohort = load_mimic_demo(
        base,
        minimum_measurements=minimum_measurements,
        plausible_min=plausible_min,
        plausible_max=plausible_max,
        strict_availability=False,
    )
    selected_stays = {int(record.stay_id) for record in cohort.records}

    intimes: dict[int, datetime] = {}
    with gzip.open(base / "icu" / "icustays.csv.gz", "rt", newline="") as handle:
        for row in csv.DictReader(handle):
            stay_id = int(row["stay_id"])
            if stay_id in selected_stays:
                intimes[stay_id] = datetime.fromisoformat(row["intime"])

    stored_by_order: dict[int, tuple[int, int] | None] = {}
    missing_storetime = 0
    with gzip.open(base / "icu" / "chartevents.csv.gz", "rt", newline="") as handle:
        for order, row in enumerate(csv.DictReader(handle)):
            if row["itemid"] != "220181":
                continue
            try:
                stay_id = int(row["stay_id"])
            except ValueError:
                continue
            intime = intimes.get(stay_id)
            if intime is None:
                continue
            if not row["storetime"]:
                stored_by_order[order] = None
                missing_storetime += 1
                continue
            charttime = datetime.fromisoformat(row["charttime"])
            storetime = datetime.fromisoformat(row["storetime"])
            stored_by_order[order] = (
                int((storetime - intime).total_seconds()),
                int((storetime - charttime).total_seconds()),
            )

    output: list[AvailabilityRecord] = []
    unresolved_events = 0
    for record in cohort.records:
        completions: list[int | None] = []
        delays: list[int] = []
        for packet in record.bins:
            stored: list[int] = []
            complete = True
            for measurement in packet:
                timing = stored_by_order.get(measurement.order)
                if timing is None:
                    complete = False
                    unresolved_events += 1
                    continue
                stored_second, delay = timing
                stored.append(stored_second)
                delays.append(delay)
            completions.append(max(stored) if complete and stored else None)
        output.append(AvailabilityRecord(record, tuple(completions), tuple(delays)))

    flow: dict[str, int | str] = {
        **cohort.flow,
        "availability_records": len(output),
        "selected_rows_without_storetime": missing_storetime,
        "selected_events_without_resolved_storetime": unresolved_events,
    }
    contract: dict[str, int | str | bool] = {
        **cohort.contract,
        "strict_availability": False,
        "availability_proxy": "chartevents.storetime",
        "packet_ready_rule": "all_valid_events_in_packet_stored_by_packet_end_plus_grace",
        "channel_uses_target": False,
    }
    return AvailabilityCohort(tuple(output), flow, contract)


def empirical_mask_distribution(
    records: Iterable[AvailabilityRecord], grace_minutes: int
) -> dict[int, F]:
    values = tuple(records)
    if not values:
        raise ValueError("não há registros para estimar o canal")
    counts = Counter(record.mask(grace_minutes) for record in values)
    distribution = {mask: F(count, len(values)) for mask, count in sorted(counts.items())}
    if sum(distribution.values(), F(0)) != 1:
        raise ArithmeticError("distribuição empírica de máscaras não normalizada")
    return distribution


def independent_mask_distribution(mask_distribution: dict[int, F], bins: int = 4) -> dict[int, F]:
    """Produto de Bernoulli com as mesmas marginais de recepção."""

    if sum(mask_distribution.values(), F(0)) != 1:
        raise ValueError("distribuição de máscaras inválida")
    received = [
        sum((mass for mask, mass in mask_distribution.items() if mask & (1 << packet)), F(0))
        for packet in range(bins)
    ]
    output: dict[int, F] = {}
    for mask in range(1 << bins):
        mass = F(1)
        for packet, probability in enumerate(received):
            mass *= probability if mask & (1 << packet) else 1 - probability
        if mass:
            output[mask] = mass
    if sum(output.values(), F(0)) != 1:
        raise ArithmeticError("produto de marginais não normalizado")
    return output


def condition_nonempty(mask_distribution: dict[int, F]) -> dict[int, F]:
    retained = 1 - mask_distribution.get(0, F(0))
    if retained <= 0:
        raise ValueError("canal não possui massa fora da máscara vazia")
    return {mask: mass / retained for mask, mass in mask_distribution.items() if mask != 0}


def mask_total_variation(left: dict[int, F], right: dict[int, F]) -> F:
    masks = set(left) | set(right)
    return sum((abs(left.get(mask, F(0)) - right.get(mask, F(0))) for mask in masks), F(0)) / 2


def build_kernel_from_masks(
    records: Iterable[PatientRecord],
    spec: CodecSpec,
    mask_distribution: dict[int, F],
) -> tuple[list[list[F]], tuple[tuple[int, ...], ...]]:
    if any(mask < 0 or mask >= 1 << spec.bins or mass < 0 for mask, mass in mask_distribution.items()):
        raise ValueError("máscara ou massa inválida")
    if sum(mask_distribution.values(), F(0)) != 1:
        raise ValueError("distribuição de máscaras não normalizada")
    distributions: list[dict[tuple[int, ...], F]] = []
    for record in records:
        distribution: dict[tuple[int, ...], F] = {}
        for mask, mass in mask_distribution.items():
            state = state_for_mask(record, spec, mask)
            distribution[state] = distribution.get(state, F(0)) + mass
        distributions.append(distribution)
    alphabet = tuple(sorted({state for distribution in distributions for state in distribution}))
    kernel = [[distribution.get(state, F(0)) for state in alphabet] for distribution in distributions]
    if any(sum(row, F(0)) != 1 for row in kernel):
        raise ArithmeticError("kernel empírico não normalizado")
    return kernel, alphabet


def mask_distribution_json(distribution: dict[int, F], bins: int = 4) -> dict[str, dict[str, float | str]]:
    return {
        format(mask, f"0{bins}b"): {"mass": str(mass), "mass_float": float(mass)}
        for mask, mass in sorted(distribution.items())
    }


def availability_summary(records: Iterable[AvailabilityRecord], grace_minutes: int) -> dict[str, float | int]:
    values = tuple(records)
    delays = sorted(delay / 60 for record in values for delay in record.event_delays_seconds)
    masks = [record.mask(grace_minutes) for record in values]

    def quantile(probability: float) -> float | None:
        if not delays:
            return None
        return delays[round(probability * (len(delays) - 1))]

    return {
        "records": len(values),
        "events": len(delays),
        "delay_minutes_mean": mean(delays) if delays else None,
        "delay_minutes_median": median(delays) if delays else None,
        "delay_minutes_p90": quantile(0.90),
        "delay_minutes_p95": quantile(0.95),
        "delay_minutes_p99": quantile(0.99),
        "negative_delays": sum(delay < 0 for delay in delays),
        "full_masks": sum(mask == 15 for mask in masks),
        "partial_nonempty_masks": sum(mask not in {0, 15} for mask in masks),
        "empty_masks": sum(mask == 0 for mask in masks),
    }
