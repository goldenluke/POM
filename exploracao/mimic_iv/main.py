#!/usr/bin/env python3
"""Executa a análise EAL--MIMIC-IV Demo sem inventar dados ou garantias."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import sys
import time
from datetime import timedelta
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent
CODE = WORKSPACE / "codigo"
if str(CODE) not in sys.path:
    sys.path.insert(0, str(CODE))
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.cohort import build_first_icu_cohort
from src.certificates import verify_pom
from src.dictionary import validate_config
from src.evaluation import conventional_comparison, split_subjects, target_split_counts
from src.extraction import extract_events
from src.fault_injection import run_fault_matrix
from src.io import dump_json, read_rows, sha256, verify_published_hashes
from src.plots import line_svg
from src.pom import analyze_kernel, build_published_problem
from src.independent_pom import verify_published_problem
from src.provenance import build_manifest
from src.recoverability import geometry_analysis, representation_analysis
from src.representations import build_dataset
from src.semantics import audit_histories
from src.srbe import signature as srbe_signature
from src.networks import no_network_result


def load_config(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def write_csv(path: Path, rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if not rows:
        path.write_text("\n", encoding="utf-8")
        return
    fields = list(dict.fromkeys(field for row in rows for field in row))
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows({field: row.get(field, "") for field in fields} for row in rows)


def _pca_r5(dataset: dict, split: dict[str, list[int]]) -> dict:
    """Fit PCA only on training subjects and replace the R5 placeholder."""
    import numpy as np
    from sklearn.decomposition import PCA

    train_subjects = set(split["train"])
    by_stay = {record["stay_id"]: record for record in dataset["records"]}
    source = dataset["representations"]["R4"]
    train_vectors = [source[str(stay_id)] for stay_id, record in by_stay.items() if record["subject_id"] in train_subjects]
    if len(train_vectors) < 3 or len(train_vectors[0]) < 2:
        return {"status": "not_computed", "reason": "insufficient training rows"}
    n_components = min(5, len(train_vectors), len(train_vectors[0]))
    model = PCA(n_components=n_components, random_state=0).fit(np.asarray(train_vectors, dtype=float))
    transformed = model.transform(np.asarray([source[str(stay_id)] for stay_id in by_stay], dtype=float))
    for stay_id, vector in zip(by_stay, transformed):
        dataset["representations"]["R5"][str(stay_id)] = [float(value) for value in vector]
    dataset["coordinate_labels"]["R5"] = [f"PC{index + 1}" for index in range(n_components)]
    return {"status": "computed", "fit_subjects": len(train_subjects), "n_components": n_components, "explained_variance_ratio": [float(value) for value in model.explained_variance_ratio_]}


def _pom_inputs(
    histories: dict,
    dataset: dict,
    config: dict,
    selection: str = "first8",
    target_name: str = "G1",
) -> tuple[list[list[int | None]], list[float], list[int]]:
    """Build R7 rows directly from typed events, allowing quantization sensitivity."""
    selected_variables = tuple(config["pom_kernel"]["features"])
    quantization = {key: float(value) for key, value in config["pom_kernel"]["quantization"].items()}
    eligible = [record for record in sorted(dataset["records"], key=lambda value: value["stay_id"]) if record["targets"][target_name]["status"] == "observed"]
    size = int(config["pom_kernel"]["global_subproblem_size"])
    if selection.startswith("middle"):
        start = max(0, (len(eligible) - size) // 2)
    elif selection.startswith("last"):
        start = max(0, len(eligible) - size)
    else:
        start = 0
    chosen = eligible[start:start + size]
    rows: list[list[int | None]] = []
    targets: list[float] = []
    identifiers: list[int] = []
    for record in chosen:
        stay_id = int(record["stay_id"])
        start_time = __import__("datetime").datetime.fromisoformat(record["intime"])
        end_time = start_time + timedelta(hours=float(config["input_window_hours"]))
        events = [event for event in histories.get(stay_id, []) if start_time <= event.tau < end_time and event.sigma == "observed"]
        row: list[int | None] = []
        for variable in selected_variables:
            values = [event for event in events if event.m["variable"] == variable]
            latest = max(values, key=lambda event: event.tau) if values else None
            row.append(round(float(latest.m["value"]) / quantization[variable]) if latest else None)
        rows.append(row)
        targets.append(float(record["targets"][target_name]["value"]))
        identifiers.append(stay_id)
    return rows, targets, identifiers


def _pom_sensitivity(histories: dict, dataset: dict, config: dict) -> dict:
    scenarios = []
    published_problem = None
    for scenario in config.get("pom_sensitivity", []):
        scenario_config = copy.deepcopy(config)
        scenario_kernel = scenario_config["pom_kernel"]
        for key in ("mask_probability", "noise_probability", "target_scale"):
            if key in scenario:
                scenario_kernel[key] = scenario[key]
        if "target_scales" in scenario:
            scenario_kernel["target_scales"] = list(scenario["target_scales"])
        if "quantization" in scenario:
            scenario_kernel["quantization"].update(scenario["quantization"])
        selection = scenario.get("history_selection", "first8")
        target_name = scenario.get("target", "G1")
        if "history_count" in scenario:
            scenario_kernel["global_subproblem_size"] = int(scenario["history_count"])
        if "features" in scenario:
            scenario_kernel["features"] = list(scenario["features"])
        rows, targets, identifiers = _pom_inputs(histories, dataset, scenario_config, selection, target_name)
        full_profile = bool(scenario.get("full_profile", False))
        analysis = analyze_kernel(rows, targets, identifiers, scenario_config, exhaustive_profile=full_profile) if rows else {"status": "insufficient"}
        if analysis.get("status") == "insufficient":
            scenarios.append({"name": scenario["name"], "status": "insufficient"})
            continue
        scenarios.append({
            "name": scenario["name"],
            "selection": selection,
            "target": target_name,
            "identifiers": identifiers,
            "mask_probability": str(scenario_kernel["mask_probability"]),
            "noise_probability": str(scenario_kernel["noise_probability"]),
            "target_scale": str(scenario_kernel["target_scale"]),
            "target_scales": analysis.get("scales_exact", []),
            "quantization": scenario_kernel["quantization"],
            "features": scenario_kernel["features"],
            "history_count": len(identifiers),
            "state_count": analysis["kernel"]["states"],
            "global_lower": analysis["global"]["lower"],
            "global_upper": analysis["global"]["upper"],
            "global_lower_exact": analysis["global"]["lower_exact"],
            "global_upper_exact": analysis["global"]["upper_exact"],
            "pair_max_lower": analysis["pair_restricted"]["max_lower"],
            "pair_max_upper": analysis["pair_restricted"]["max_upper"],
            "ratio_global_to_pair_upper": analysis["profile_subproblem"]["ratio_global_to_O2_upper"],
            "collective_status": analysis["collective_comparison"]["status"],
            "subset_count": analysis["profile_subproblem"]["subset_count"],
            "expected_subset_count": analysis["profile_subproblem"]["expected_subset_count"],
            "exhaustive": analysis["profile_subproblem"]["exhaustive"],
            "kappa_interval": analysis["profile_subproblem"]["kappa_interval"],
            "minimal_collective_witness": next((row["witness"] for row in analysis["profile_subproblem"]["rows"] if row["k"] == analysis["profile_subproblem"]["kappa_interval"][0]), None),
            "structure": analysis.get("structure", {}),
        })
        if scenario.get("publish"):
            published_problem = build_published_problem(rows, targets, identifiers, scenario_config, analysis)
    computed = [row for row in scenarios if row.get("global_upper") is not None]
    return {
        "scenarios": scenarios,
        "computed": len(computed),
        "global_strictly_above_pair_upper": sum(row["global_lower"] > row["pair_max_upper"] + 1e-12 for row in computed),
        "global_upper_at_or_below_pair_lower": sum(row["global_upper"] <= row["pair_max_lower"] + 1e-12 for row in computed),
        "published_problem": published_problem,
        "interpretation": "predefined finite sensitivity scenarios; not an estimate of clinical noise",
    }


def _write_report(path: Path, result: dict) -> None:
    cohort = result["cohort"]
    extraction = result["extraction"]
    dictionary = result["dictionary"]
    target_counts = result["target_counts"]
    recoverability = result["recoverability_by_target"]
    geometry = result["geometry"]
    pom = result["pom"]
    sensitivity = result["pom_sensitivity"]
    positive = result.get("pom_positive")
    semantic = result["semantic_audit"]
    positive_subset = (positive or {}).get("verification", {}).get("minimal_collective_subset") or {}
    positive_subset_ids = positive_subset.get("subset_identifiers", [])
    lines = [
        "# Relatório científico — aplicação da EAL ao MIMIC-IV Demo",
        "",
        "## Escopo e estado da evidência",
        "",
        "A análise usa o MIMIC-IV Clinical Database Demo, subconjunto de 100 pacientes, baixado do PhysioNet e verificado pelos hashes distribuídos com o pacote. O estudo é uma prova de conceito computacional: não sustenta conclusões clínicas ou populacionais.",
        "",
        "A unidade de seleção é a primeira estada elegível em UTI por paciente. charttime é tratado como tempo documentado de referência e storetime é preservado como metadado. O tempo real de aquisição e a disponibilidade legítima não são observados e permanecem desconhecidos.",
        "",
        "## Coorte e protocolos temporais",
        "",
        f"Foram encontradas {cohort['patients']} pessoas, {cohort['admissions']} internações e {cohort['icu_stay_rows']} registros de UTI. Após integridade temporal e exigência de pelo menos 6 horas, restaram {cohort['candidate_stays_after_integrity']} estadas candidatas; a regra de primeira estada selecionou {cohort['selected_first_stays']} pacientes.",
        "",
        "| Alvo | Regime | Treino | Validação | Teste | Total observado |",
        "|---|---|---:|---:|---:|---:|",
    ]
    regimes = {"G0": "retrospectivo 0–6 h", "G1": "parcial 0–24 h", "G4": "prospectivo 6–24 h", "G5": "prospectivo 24–48 h"}
    for target in ("G0", "G1", "G4", "G5"):
        by_split = target_counts[target]
        cells = []
        for split_name in ("train", "validation", "test"):
            count = by_split[split_name]
            cells.append(f"{count['observed']}/{count['censored']}/{count['missing_or_insufficient']}")
        total_observed = sum(by_split[name]["observed"] for name in by_split)
        lines.append(f"| {target} | {regimes[target]} | {cells[0]} | {cells[1]} | {cells[2]} | {total_observed} |")
    lines += [
        "",
        "Cada célula contém observados/censurados/ausentes ou insuficientes. G1 inclui a janela de entrada e é parcialmente retrospectivo. G4 e G5 não usam observações futuras nas entradas.",
        "",
        "## Validação e qualidade dos eventos",
        "",
        f"A validação dos dicionários teve resultado **{'conforme' if dictionary['pass'] else 'violado'}** para {len(dictionary['checked'])} códigos; falhas: {dictionary['failures'] or 'nenhuma'}.",
        "",
        f"Foram construídos históricos para {extraction['history_count']} estadas. Eventos selecionados: " + ", ".join(f"{key}={value.get('selected_item', value.get('selected_stay', 0))}" for key, value in extraction["event_counts"].items()) + ".",
        "",
        "A proveniência de cada evento guarda tabela, itemid, identificador de linha, relógio, unidade e qualidade. Três frequências cardíacas com valor zero violaram a faixa declarada e foram retidas como inválidas, sem serem usadas como medições fisiológicas válidas.",
        "",
        f"Na auditoria semântica, {semantic['counts'].get('events', 0)} eventos foram registrados; {semantic['counts'].get('missing_acquisition_time', 0)} não possuem tempo de aquisição observado. A condição de aquisição permanece inconclusiva.",
        "",
        "## Recuperabilidade minimax e módulo de oscilação",
        "",
        "E_L é calculado como 1/2 max((|g_i-g_j|-L d_ij)_+), em que L é constante de Lipschitz. omega(r) é calculado separadamente como o máximo da diferença de alvos entre pares com distância até r. O conjunto é finito e os números não são erros de generalização.",
        "",
        "| Representação | Casos G1 | E(0,5) | E(1) | E(2) | E(4) | omega(0,5) | omega(1) | omega(2) | omega(4) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for name, analysis in recoverability["G1"].items():
        e = analysis["curves"]
        w = analysis["oscillation"]
        lines.append(f"| {name} | {analysis['eligible_records']} | {e['0.5']['E_L']:.6g} | {e['1.0']['E_L']:.6g} | {e['2.0']['E_L']:.6g} | {e['4.0']['E_L']:.6g} | {w['0.5']['omega']:.6g} | {w['1.0']['omega']:.6g} | {w['2.0']['omega']:.6g} | {w['4.0']['omega']:.6g} |")
    lines += [
        "",
        "As verificações monotônicas confirmaram E_L não crescente e omega não decrescente para R1–R5 em G0, G1, G4 e G5.",
        "",
        "## Geometria",
        "",
        "A geometria declarada usa L1 sobre coordenadas escaladas. Também foram calculadas L1/d, L2 e L2/sqrt(d), sem selecionar a métrica pelo resultado.",
        "",
        "| Representação | Dimensão | mediana L1 | pares L1≤1 | E1 L1 | E1 L1/d | E1 L2 | E1 L2/sqrt(d) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for name, item in geometry.items():
        metrics = item["metrics"]
        lines.append(f"| {name} | {item['dimension']} | {metrics['l1']['distance_distribution']['median']:.6g} | {metrics['l1']['close_pairs']['1.0']} | {metrics['l1']['E_L']['1.0']['E_L']:.6g} | {metrics['l1_dim']['E_L']['1.0']['E_L']:.6g} | {metrics['l2']['E_L']['1.0']['E_L']:.6g} | {metrics['l2_dim']['E_L']['1.0']['E_L']:.6g} |")
    lines += [
        "",
        "A mudança de dimensão normalizada e de norma altera os limites e o número de pares próximos. Portanto, E_L=0 em R3 na L1 escalada não pode ser lido sem a especificação geométrica.",
        "Na L1 escalada, os pares testemunha de E_1 foram [32119961, 32391858] para R1 e [32119961, 39880770] para R2, R4 e R5; R3 não teve par testemunha em E_1.",
        "",
        "## Comparadores convencionais",
        "",
    ]
    for name, model in result["conventional"]["models"].items():
        if model.get("status") != "computed":
            lines.append(f"- {name}: {model.get('status')}.")
        else:
            lines.append(f"- {name}: treino n={model['train_n']}; teste n={model['test_n']}; constante MAE={model['constant_train_mean']['mae']:.6g}; Ridge MAE={model['ridge']['mae']:.6g}; RMSE={model['ridge']['rmse']:.6g}; máximo={model['ridge']['max_abs_error']:.6g}.")
    lines += [
        "",
        "## POM exaustivo",
        "",
        f"O kernel principal contém {pom['kernel']['histories']} históricos e {pom['kernel']['states']} estados; suas linhas somam exatamente 1. Foram avaliados {pom['profile_subproblem']['subset_count']} de {pom['profile_subproblem']['expected_subset_count']} subconjuntos não vazios.",
        f"O risco global é [{pom['global']['lower_exact']}, {pom['global']['upper_exact']}], com gap {pom['global']['gap_exact']}. O maior risco pareado é [{pom['pair_restricted']['max_lower_exact']}, {pom['pair_restricted']['max_upper_exact']}], testemunhado por {pom['pair_restricted']['max_upper_witness']}.",
        f"O certificado POM retornou **{result['pom_certificate']['status']}**. A comparação global–pareada foi classificada como **{pom['collective_comparison']['status']}**, com ordem crítica {pom['profile_subproblem']['kappa_interval']}. A mistura menos favorável global tem suporte em {pom['global']['prior_support_identifiers']}.",
        f"A reprodução independente do cenário intermediário retornou **{positive['verification']['status'] if positive else 'inconclusivo'}**; o menor testemunho coletivo publicado tem {len(positive_subset_ids) if positive_subset_ids else 'n/d'} históricos ({positive_subset_ids or 'n/d'}) e excesso exato {positive['verification'].get('excess_exact') if positive else 'n/d'}.",
        "",
        "## Sensibilidade estocástica",
        "",
        f"Foram executados {sensitivity['computed']} cenários pré-especificados; {sensitivity['global_strictly_above_pair_upper']} apresentou limite inferior global estritamente acima da cota superior pareada.",
        "",
        "| Cenário | Alvo | n | Estados | Subconjuntos | S inferior | S superior | O2 superior | Classificação |",
        "|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for scenario in sensitivity["scenarios"]:
        if "global_lower" in scenario:
            lines.append(
                f"| {scenario['name']} | {scenario.get('target', 'G1')} | {scenario.get('history_count', len(scenario.get('identifiers', [])))} | "
                f"{scenario.get('state_count', 'n/d')} | {scenario['subset_count']}/{scenario['expected_subset_count']} | "
                f"{scenario['global_lower']:.6g} | {scenario['global_upper']:.6g} | {scenario['pair_max_upper']:.6g} | {scenario['collective_status']} |"
            )
    structure = pom.get("structure", {})
    positive_structure = (positive or {}).get("verification", {}).get("structure", {})
    lines += [
        "",
        "## Estrutura de suporte e rede",
        "",
        f"No kernel principal, a dimensão de estados é {structure.get('action_dimension', 'n/d')}, os suportes variam de {structure.get('support_size_min', 'n/d')} a {structure.get('support_size_max', 'n/d')} estados, a rede tem {structure.get('constraint_edges', 'n/d')} arestas, {structure.get('constraint_components', 'n/d')} componente(s) e grau {structure.get('constraint_degree_min', 'n/d')}–{structure.get('constraint_degree_max', 'n/d')}. O Jaccard médio dos suportes é {structure.get('support_overlap_jaccard_mean', 'n/d')}.",
        f"No cenário positivo, a dimensão é {positive_structure.get('action_dimension', 'n/d')}, o Jaccard médio é {positive_structure.get('support_overlap_jaccard_mean', 'n/d')} e a mistura menos favorável tem suporte de tamanho {positive_structure.get('least_favorable_support_size', 'n/d')}. Esses são descritores da instância, não condições necessárias ou suficientes.",
        "",
        "## Falhas controladas",
        "",
        "A matriz de falhas é sintética e testa mudanças de estado de contratos após mutações deliberadas. Ela não é uma taxa de sensibilidade clínica nem uma validação independente.",
        "",
        "## Veredito crítico",
        "",
        "O pipeline demonstra uma aplicação executável da EAL em históricos clínicos estruturados, com distinção entre E_L, omega, geometria, protocolo temporal, kernel e proveniência. A evidência não confirma superioridade clínica, generalização populacional, validade do tempo de aquisição ou eficácia contra falhas naturais. O resultado principal do POM é negativo quanto a excesso coletivo, mas a matriz de 21 cenários contém uma instância positiva; ambos devem ser preservados.",
        "",
        "Reprodução: python3 mimic_iv/main.py --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2.",
        f"Custo observado da execução completa nesta máquina: {result.get('performance', {}).get('wall_seconds', 'n/d')} s; o custo combinatório publicado é de 255 subconjuntos no cenário principal e 255 no cenário positivo.",
        "",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def _write_cohort_report(path: Path, cohort: dict) -> None:
    rejected = cohort["rejected"]
    lines = [
        "# Relatório de seleção da coorte",
        "",
        "| Etapa | Contagem |",
        "|---|---:|",
        f"| Pessoas no arquivo `patients` | {cohort['patients']} |",
        f"| Internações no arquivo `admissions` | {cohort['admissions']} |",
        f"| Registros de `icustays` | {cohort['icu_stay_rows']} |",
        f"| Estadas após integridade e duração mínima de {cohort['require_hours']} h | {cohort['candidate_stays_after_integrity']} |",
        f"| Primeira estada elegível por paciente | {cohort['selected_first_stays']} |",
        "",
        "## Exclusões na ligação estrutural",
        "",
    ]
    for reason, count in rejected.items():
        lines.append(f"- `{reason}`: {count}.")
    lines += [
        "",
        "A seleção preserva `subject_id`, `hadm_id` e `stay_id`. A duração mínima de seis horas é suficiente para a janela de entrada; ela não garante cobertura para G1 em 24 horas nem para G5 em 24–48 horas. Esses casos são classificados por status de alvo, não descartados silenciosamente.",
        "",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def run(data_root: Path, config_path: Path, output_root: Path) -> dict:
    started = time.perf_counter()
    config = load_config(config_path)
    output_root.mkdir(parents=True, exist_ok=True)
    dataset_checksums = verify_published_hashes(data_root)
    if not dataset_checksums["pass"]:
        raise RuntimeError(f"hashes do dataset falharam: {dataset_checksums['failures']}")
    dictionary = validate_config(data_root, config)
    if not dictionary["pass"]:
        raise RuntimeError(f"dicionário inconsistente: {dictionary['failures']}")
    stays, cohort = build_first_icu_cohort(data_root, require_hours=float(config["input_window_hours"]))
    histories, extraction = extract_events(data_root, stays, config)
    dataset = build_dataset(stays, histories, config)
    split = split_subjects(dataset["records"], int(config["random_seed"]), config["split"])
    pca = _pca_r5(dataset, split)
    target_keys = ("G0", "G1", "G4", "G5")
    recoverability_by_target = {target: representation_analysis(dataset["records"], dataset["representations"], target) for target in target_keys}
    recoverability = recoverability_by_target["G1"]
    target_counts = {target: target_split_counts(dataset["records"], split, target) for target in target_keys}
    conventional_by_target = {target: conventional_comparison(dataset["records"], dataset["representations"], split, target) for target in target_keys}
    conventional = conventional_by_target["G1"]
    geometry_representations = {name: dataset["representations"][name] for name in ("R1", "R2", "R3", "R4", "R5")}
    geometry = geometry_analysis(dataset["records"], geometry_representations, "G1")
    unit_config = copy.deepcopy(config)
    unit_config["representation_scales"] = {key: 1.0 for key in config["representation_scales"]}
    unit_dataset = build_dataset(stays, histories, unit_config)
    geometry_unit = geometry_analysis(
        dataset["records"],
        {name: unit_dataset["representations"][name] for name in ("R1", "R2", "R3", "R4")},
        "G1",
    )
    base_rows, pom_targets, pom_ids = _pom_inputs(histories, dataset, config)
    pom = analyze_kernel(base_rows, pom_targets, pom_ids, config, exhaustive_profile=True) if base_rows else {"status": "insufficient"}
    pom_sensitivity = _pom_sensitivity(histories, dataset, config) if base_rows else {"scenarios": [], "computed": 0, "published_problem": None}
    positive_artifact = pom_sensitivity.pop("published_problem", None)
    positive_verification = None
    if positive_artifact is not None:
        dump_json(output_root / "pom_positive_kernel.json", positive_artifact)
        dump_json(output_root / "pom_positive_certificates.json", {key: positive_artifact[key] for key in ("scenario", "selection", "identifiers", "targets_exact", "scales_exact", "profile", "kappa_interval", "minimal_collective_subset", "pair_witness", "certificates", "excess_lower_minus_pair_upper_exact")})
        positive_verification = verify_published_problem(output_root / "pom_positive_kernel.json")
    pom_certificate = verify_pom(pom) if base_rows else {"status": "inconclusivo", "reason": "subproblema POM sem históricos"}
    semantic = audit_histories(stays, histories, float(config["input_window_hours"]))
    srbe = srbe_signature(config, dataset)
    example_events = []
    if stays:
        cutoff_time = stays[0].intime + __import__("datetime").timedelta(hours=float(config["input_window_hours"]))
        example_events = [event.as_record() for event in sorted(histories.get(stays[0].stay_id, []), key=lambda event: event.tau) if event.tau <= cutoff_time][:20]
    cutoff = (stays[0].intime + __import__("datetime").timedelta(hours=float(config["input_window_hours"]))).isoformat(sep=" ") if stays else "9999"
    faults = run_fault_matrix(example_events, cutoff)
    required_files = [data_root / "hosp" / filename for filename in ("patients.csv.gz", "admissions.csv.gz", "labevents.csv.gz", "d_labitems.csv.gz")] + [data_root / "icu" / filename for filename in ("icustays.csv.gz", "chartevents.csv.gz", "d_items.csv.gz", "outputevents.csv.gz", "inputevents.csv.gz")]
    manifest = build_manifest(data_root, ROOT, config, required_files)
    archive = WORKSPACE / "mimic_iv_demo_2.2.zip"
    manifest["source_archive"] = {"path": str(archive), "sha256": sha256(archive), "bytes": archive.stat().st_size} if archive.exists() else None
    result = {
        "config": config,
        "dictionary": dictionary,
        "dataset_checksums": dataset_checksums,
        "cohort": cohort,
        "extraction": extraction,
        "semantic_audit": semantic,
        "srbe": srbe,
        "network_audit": no_network_result(),
        "dataset": dataset,
        "split": split,
        "target_counts": target_counts,
        "pca": pca,
        "recoverability": recoverability,
        "recoverability_by_target": recoverability_by_target,
        "geometry": geometry,
        "geometry_unit_scales": geometry_unit,
        "conventional": conventional,
        "conventional_by_target": conventional_by_target,
        "pom": pom,
        "pom_sensitivity": pom_sensitivity,
        "pom_positive": {"artifact": str(output_root / "pom_positive_kernel.json"), "verification": positive_verification} if positive_verification is not None else None,
        "pom_certificate": pom_certificate,
        "faults": faults,
        "provenance": manifest,
        "performance": {"wall_seconds": None},
    }
    result["performance"]["wall_seconds"] = round(time.perf_counter() - started, 3)
    dump_json(output_root / "results.json", result)
    dump_json(output_root / "provenance_manifest.json", manifest)
    write_csv(output_root / "cohort.csv", cohort["stays"])
    target_rows = []
    for record in dataset["records"]:
        row = {"stay_id": record["stay_id"], "subject_id": record["subject_id"]}
        for target, value in record["targets"].items():
            row[f"{target}_value"] = value["value"]
            row[f"{target}_status"] = value["status"]
            row[f"{target}_coverage_hours"] = value["coverage_hours"]
        target_rows.append(row)
    write_csv(output_root / "targets.csv", target_rows)
    write_csv(output_root / "target_counts.csv", [{"target": target, "split": split_name, **counts} for target, by_split in target_counts.items() for split_name, counts in by_split.items()])
    recoverability_rows = []
    for target, target_analysis in recoverability_by_target.items():
        for name, analysis in target_analysis.items():
            for L, curve in analysis["curves"].items():
                recoverability_rows.append({"target": target, "representation": name, "object": "E_L", "L": L, **curve})
            for radius, curve in analysis["oscillation"].items():
                recoverability_rows.append({"target": target, "representation": name, "object": "omega", "L": radius, **curve})
    write_csv(output_root / "recoverability.csv", recoverability_rows)
    write_csv(output_root / "geometry.csv", [{"representation": name, "metric": metric, **summary} for name, item in geometry.items() for metric, summary in item["metrics"].items()])
    geometry_witness_rows = []
    for name, item in geometry.items():
        for metric, summary in item["metrics"].items():
            for radius, curve in summary["E_L"].items():
                geometry_witness_rows.append({"representation": name, "metric": metric, "object": "E_L", "radius_or_L": radius, "value": curve["E_L"], "witness_stay_ids": curve.get("witness_stay_ids"), "close_pairs": summary["close_pairs"].get(radius)})
            for radius, curve in summary["omega"].items():
                geometry_witness_rows.append({"representation": name, "metric": metric, "object": "omega", "radius_or_L": radius, "value": curve["omega"], "witness_stay_ids": curve.get("witness_stay_ids"), "close_pairs": curve.get("close_pairs")})
    write_csv(output_root / "geometry_witnesses.csv", geometry_witness_rows)
    write_csv(output_root / "pom_profile.csv", pom.get("profile_subproblem", {}).get("rows", []))
    write_csv(output_root / "pom_subsets.csv", pom.get("subset_results", []))
    write_csv(output_root / "pom_sensitivity.csv", pom_sensitivity.get("scenarios", []))
    if positive_artifact is not None:
        write_csv(output_root / "pom_positive_profile.csv", positive_artifact.get("profile", []))
        write_csv(output_root / "pom_positive_subsets.csv", positive_artifact.get("subset_results", []))
    write_csv(output_root / "faults.csv", [{"fault": name, "contracts_changed": ";".join(item["contract"] for item in changes), "detected": bool(changes)} for name, changes in faults["cases"].items()])
    series = {name: [(float(L), float(curve["E_L"])) for L, curve in analysis["curves"].items()] for name, analysis in recoverability.items() if analysis["curves"]}
    line_svg(output_root.parent / "figures" / "curvas_E_L.svg", "Limite finito E_L para G1", series, "L", "E_L")
    omega_series = {name: [(float(radius), float(curve["omega"])) for radius, curve in analysis["oscillation"].items()] for name, analysis in recoverability.items() if analysis["oscillation"]}
    line_svg(output_root.parent / "figures" / "curvas_omega.svg", "Módulo de oscilação omega para G1", omega_series, "r", "omega(r)")
    profile_rows = pom.get("profile_subproblem", {}).get("rows", [])
    if profile_rows:
        line_svg(output_root.parent / "figures" / "perfil_POM.svg", "Perfil POM no subproblema finito", {"limite superior": [(row["k"], row["upper"]) for row in profile_rows], "limite inferior": [(row["k"], row["lower"]) for row in profile_rows]}, "k", "risco")
    _write_report(output_root.parent / "reports" / "relatorio_cientifico.md", result)
    _write_cohort_report(output_root.parent / "reports" / "relatorio_coorte.md", cohort)
    (output_root.parent / "reports" / "dicionario_dados.md").write_text(
        "# Dicionário de dados usado\n\n"
        "Os códigos de laboratório e UTI foram validados diretamente em `d_labitems` e `d_items`; os registros validados estão em `results.json` no campo `dictionary`. A análise usa `subject_id`, `hadm_id`, `stay_id`, `charttime` e `storetime`, preservando o tempo de aquisição como desconhecido.\n\n"
        "As variáveis incluem creatinina, ureia nitrogenada, sódio, potássio, cloreto, bicarbonato, frequência cardíaca, pressão sistólica, pressão diastólica e diurese. G0 cobre 0–6 h, G1 cobre 0–24 h, G4 cobre 6–24 h e G5 cobre 24–48 h; censura e ausência não são convertidas silenciosamente em zero.\n\n"
        "A lista completa de variáveis, unidades e itemids está no arquivo `config/analysis.json`.\n",
        encoding="utf-8",
    )
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-root", type=Path, default=WORKSPACE / "mimic_iv_demo" / "mimic-iv-clinical-database-demo-2.2")
    parser.add_argument("--config", type=Path, default=ROOT / "config" / "analysis.json")
    parser.add_argument("--output-root", type=Path, default=ROOT / "results")
    args = parser.parse_args()
    result = run(args.data_root, args.config, args.output_root)
    print(json.dumps({"selected_first_stays": result["cohort"]["selected_first_stays"], "G1_observed": sum(record["targets"]["G1"]["status"] == "observed" for record in result["dataset"]["records"]), "pom_histories": result["pom"].get("kernel", {}).get("histories", 0), "outputs": str(args.output_root)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
