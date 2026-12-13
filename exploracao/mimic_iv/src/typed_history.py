"""Eventos tipados, snapshots e estados de disponibilidade."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from datetime import datetime, timedelta
from typing import Any, Iterable


@dataclass(frozen=True)
class Event:
    """Mapeamento explícito de e=(i,u,v,tau,c,a,m,q,p,sigma).

    i=subject_id, u=hadm_id, v=stay_id, tau=tempo de referência,
    c=relógio/documento do evento, a=tempo de aquisição (desconhecido),
    m=medida tipada, q=qualidade, p=proveniência, sigma=estado semântico.
    """

    i: int
    u: int
    v: int
    tau: datetime
    c: str
    a: datetime | None
    m: dict[str, Any]
    q: dict[str, Any]
    p: dict[str, Any]
    sigma: str

    def as_record(self) -> dict[str, Any]:
        record = asdict(self)
        record["tau"] = self.tau.isoformat(sep=" ")
        record["a"] = self.a.isoformat(sep=" ") if self.a else None
        return record


@dataclass(frozen=True)
class Snapshot:
    subject_id: int
    hadm_id: int
    stay_id: int
    cutoff: datetime
    events: tuple[Event, ...]
    admissible: bool

    def by_variable(self) -> dict[str, list[Event]]:
        values: dict[str, list[Event]] = {}
        for event in self.events:
            values.setdefault(str(event.m["variable"]), []).append(event)
        return values


def materialize(events: Iterable[Event], cutoff: datetime, subject_id: int, hadm_id: int, stay_id: int) -> Snapshot:
    selected = tuple(sorted((event for event in events if event.tau <= cutoff), key=lambda event: event.tau))
    return Snapshot(subject_id, hadm_id, stay_id, cutoff, selected, True)


def window(events: Iterable[Event], start: datetime, end: datetime) -> tuple[Event, ...]:
    return tuple(sorted((event for event in events if start <= event.tau < end), key=lambda event: event.tau))


def hours_since(start: datetime, instant: datetime) -> float:
    return (instant - start).total_seconds() / 3600.0
