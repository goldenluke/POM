"""Assinatura explícita do Sistema Representacional Biológico Estruturado."""

from __future__ import annotations

from typing import Any


def signature(config: dict[str, Any], dataset: dict[str, Any]) -> dict[str, Any]:
    return {
        "historical_domain": "eventos estruturados de hosp/ e icu/ ligados por subject_id, hadm_id e stay_id",
        "observational_reference": "R0: sequência de eventos tipados e ordenados, sem alegar completude biológica",
        "representations": {
            "R1": "última observação por variável nos primeiros 6 h, com zero sem máscara explícita",
            "R2": "média, mínimo, máximo, mediana, desvio-padrão por variável nos primeiros 6 h",
            "R3": "média por hora em seis intervalos regulares",
            "R4": "estatísticas de R2 mais máscara e extensão temporal por variável",
            "R5": "PCA de R4 ajustada apenas em sujeitos de treino",
            "R6": "não executada: não há justificativa para autoencoder no demo de 100 pacientes",
            "R7": "estado quantizado de três variáveis usado como base de kernel finito",
        },
        "target": {"G1": "máximo de creatinina em 0--24 h", "G2": "diferença entre a última e a primeira creatinina em 0--24 h", "G3": "diurese acumulada em 0--24 h", "G5": "máximo de creatinina em 24--48 h, com censura de alta"},
        "operators": {"aggregation": "fixed-window summaries", "time_cut": "intime + 6 h for inputs", "pca": "training-only fit", "kernel": "finite controlled masking/noise/quantization"},
        "scales": config["representation_scales"],
        "coordinate_labels": dataset["coordinate_labels"],
    }
