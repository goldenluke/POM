"""Particionamento por paciente e formação de blocos disjuntos."""

from __future__ import annotations

import random
from collections import defaultdict
from typing import Iterable

from .data import PatientRecord


def partition_records(
    records: Iterable[PatientRecord],
    seed: int,
    ratios: tuple[float, float, float] = (0.6, 0.2, 0.2),
) -> dict[str, tuple[PatientRecord, ...]]:
    """Particiona por identificador sem consultar o alvo."""

    values = list(records)
    if abs(sum(ratios) - 1.0) > 1e-12 or any(value <= 0 for value in ratios):
        raise ValueError("razões de partição inválidas")
    identities = [record.patient_id for record in values]
    if len(set(identities)) != len(identities):
        raise ValueError("mais de um histórico por paciente")
    rng = random.Random(seed)
    rng.shuffle(values)
    train_end = int(len(values) * ratios[0])
    validation_end = train_end + int(len(values) * ratios[1])
    result = {
        "train": tuple(values[:train_end]),
        "validation": tuple(values[train_end:validation_end]),
        "test": tuple(values[validation_end:]),
    }
    sets = [{record.patient_id for record in part} for part in result.values()]
    if any(left & right for index, left in enumerate(sets) for right in sets[index + 1 :]):
        raise AssertionError("paciente presente em mais de uma partição")
    return result


def disjoint_blocks(
    records: Iterable[PatientRecord],
    block_size: int,
    seed: int,
    maximum_blocks: int | None = None,
) -> tuple[tuple[PatientRecord, ...], ...]:
    values = list(records)
    if block_size < 2:
        raise ValueError("bloco precisa ter pelo menos dois históricos")
    random.Random(seed).shuffle(values)
    count = len(values) // block_size
    if maximum_blocks is not None:
        count = min(count, maximum_blocks)
    return tuple(tuple(values[index * block_size : (index + 1) * block_size]) for index in range(count))


def within_site_blocks(
    records: Iterable[PatientRecord],
    block_size: int,
    seed: int,
    maximum_blocks: int | None = None,
) -> tuple[tuple[PatientRecord, ...], ...]:
    """Forma blocos dentro de hospital e não reaproveita pacientes."""

    sites: dict[str, list[PatientRecord]] = defaultdict(list)
    for record in records:
        sites[record.hospital_id or "unknown"].append(record)
    rng = random.Random(seed)
    output: list[tuple[PatientRecord, ...]] = []
    for site in sorted(sites):
        values = sites[site]
        rng.shuffle(values)
        output.extend(
            tuple(values[index : index + block_size])
            for index in range(0, len(values) - block_size + 1, block_size)
        )
    rng.shuffle(output)
    if maximum_blocks is not None:
        output = output[:maximum_blocks]
    return tuple(output)
