"""Auditoria minimax de representações clínicas longitudinais."""

from .data import (
    Cohort,
    Measurement,
    PatientRecord,
    load_challenge_2012_set,
    load_eicu_demo,
    load_mimic_demo,
)
from .representations import Channel, RepresentationConfig, representation_library
from .general_kernel import (
    critical_witness_by_enumeration,
    dual_bayes_certificate,
    helly_witness_bound,
    support_witness_from_certificate,
    verify_minimax_certificate,
    weighted_median_interval,
)
from .intervention import (
    certify_finite_catalog,
    compose_kernels,
    dual_screening_bound,
    garbling_monotonicity_certificate,
)

__all__ = [
    "Channel",
    "Cohort",
    "Measurement",
    "PatientRecord",
    "RepresentationConfig",
    "critical_witness_by_enumeration",
    "certify_finite_catalog",
    "compose_kernels",
    "dual_screening_bound",
    "dual_bayes_certificate",
    "garbling_monotonicity_certificate",
    "helly_witness_bound",
    "load_challenge_2012_set",
    "load_eicu_demo",
    "load_mimic_demo",
    "representation_library",
    "support_witness_from_certificate",
    "verify_minimax_certificate",
    "weighted_median_interval",
]
