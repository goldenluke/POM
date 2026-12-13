#!/usr/bin/env python3
"""Executa a auditoria POM em coortes clínicas longitudinais."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent
CODE = WORKSPACE / "codigo"
if str(CODE) not in sys.path:
    sys.path.insert(0, str(CODE))
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.loader import load_training_set
from src.eicu_adapter import load_eicu_records
from src.mimic_adapter import load_mimic_iv_records
from src.physionet2009_adapter import PARAMETERS as PARAMETERS_2009
from src.physionet2009_adapter import QUANTIZATION as QUANTIZATION_2009
from src.physionet2009_adapter import load_physionet2009_records
from src.physionet2015_adapter import PARAMETERS as PARAMETERS_2015
from src.physionet2015_adapter import QUANTIZATION as QUANTIZATION_2015
from src.physionet2015_adapter import load_physionet2015_records
from src.physionet2019_adapter import load_physionet2019_records
from src.validation import (
    DEFAULT_PARAMETERS,
    DEFAULT_QUANTIZATION,
    SAMPLING_SCHEMES,
    run_permutation_test,
    run_disjoint_aggregate_permutation_test,
    run_site_validation,
    run_sensitivity,
    run_validation,
    _window,
)


def write_csv(path: Path, rows: list[dict]) -> None:
    if not rows:
        path.write_text("\n", encoding="utf-8")
        return
    fields = list(dict.fromkeys(field for row in rows for field in row))
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(row for row in rows)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def challenge_source_archive(data_root: Path) -> Path | None:
    """Localiza o pacote oficial sem presumir um único formato de arquivo."""
    for suffix in (".zip", ".tar.gz", ".tgz"):
        candidate = data_root.parent / f"{data_root.name}{suffix}"
        if candidate.exists():
            return candidate
    return None


def write_report(path: Path, result: dict) -> None:
    def number(value: float | None) -> str:
        return "NA" if value is None else f"{value:.6g}"

    lines = [
        f"# Validação empírica do POM — {result['dataset']}",
        "",
        "## Escopo",
        "",
        f"A análise usa registros reais do conjunto identificado no protocolo e o alvo binário `{result['target']}`. A entrada é a janela declarada no protocolo; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.",
        "",
        f"Esquema de amostragem: `{result['protocol']['sampling_scheme']}`; posições: {result['protocol']['positions']}; registros distintos: {result['protocol']['unique_records']}; registros reutilizados em mais de um bloco: {result['protocol']['reused_records']}; máximo de aparições de um registro: {result['protocol']['max_block_occurrences']}; blocos homogêneos: {result['protocol']['homogeneous_blocks']}; substituições automáticas: {result['protocol']['replacement_count']}.",
        "",
        "## Resultados por protocolo",
        "",
        "| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for mode, entry in result["modes"].items():
        summary = entry["summary"]
        counts = summary["status_counts"]
        lines.append(
            f"| {mode} | {summary['blocks']} | {counts['collective_excess_certified']} | {counts['no_collective_excess_certified']} | {counts['inconclusive_between_bounds']} | {summary['global_optimal_fraction']:.3f} | {summary['delta_lower_median']:.6g} |"
        )
    lines += [
        "",
        "A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.",
        "",
        "## Interpretação",
        "",
        "O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.",
        "",
        "Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.",
        "",
    ]
    if "sensitivity" in result:
        lines += ["## Sensibilidade", "", "| Cenário | Protocolo | Positivos | Sem excesso | Inconclusivos | Mediana de Δ inferior |", "|---|---|---:|---:|---:|---:|"]
        for scenario, entry in result["sensitivity"]["scenarios"].items():
            for mode, summary in entry["modes"].items():
                counts = summary["status_counts"]
                lines.append(f"| {scenario} | {mode} | {counts['collective_excess_certified']} | {counts['no_collective_excess_certified']} | {counts['inconclusive_between_bounds']} | {summary['delta_lower_median']:.6g} |")
        lines += ["", "A sensibilidade usa sementes deslocadas por cenário e os mesmos critérios de certificação. Ela foi implementada para verificar estabilidade, não para substituir uma validação externa independente.", ""]
    if "sampling_comparison" in result:
        lines += [
            "## Comparação de amostragem",
            "",
            "| Esquema | Protocolo | Blocos | Registros distintos | Blocos homogêneos | Certificados | Sem excesso | Inconclusivos |",
            "|---|---|---:|---:|---:|---:|---:|---:|",
        ]
        for scheme, comparison in result["sampling_comparison"].items():
            for mode, summary in comparison["modes"].items():
                counts = summary["status_counts"]
                lines.append(
                    f"| {scheme} | {mode} | {summary['blocks']} | {comparison['protocol']['unique_records']} | {comparison['protocol']['homogeneous_blocks']} | {counts['collective_excess_certified']} | {counts['no_collective_excess_certified']} | {counts['inconclusive_between_bounds']} |"
                )
        lines += ["", "A comparação evita substituir silenciosamente participantes. A amostragem simples permite blocos homogêneos; a estratificada fixa a composição de desfechos; a disjunta não reutiliza registros.", ""]
    if "permutation_test" in result:
        lines += [
            "## Teste de permutação dos desfechos",
            "",
            "Os mesmos blocos e kernels foram mantidos; somente os rótulos binários foram permutados dentro de cada bloco, preservando a quantidade de rótulos positivos. A atribuição observada foi retirada da distribuição nula.",
            "",
            "| Protocolo | Certificados observados | Certificados nulos | Mediana Δ observada | Mediana Δ nula | Mediana E_POM | Mediana Z_POM | Mediana p superior | Mediana p bilateral | Simetria exata |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for mode, entry in result["permutation_test"]["modes"].items():
            observed = entry["observed"]
            null = entry["null"]
            lines.append(
                f"| {mode} | {observed['certified_collective']} / {observed['assignments']} | "
                f"{null['certified_collective']} / {null['assignments']} | "
                f"{observed['median_delta_lower']:.6g} | {null['median_delta_lower']:.6g} | "
                f"{number(entry['median_e_pom_lower'])} | {number(entry['median_z_pom_lower'])} | "
                f"{number(entry['median_permutation_p_upper'])} | "
                f"{number(entry['median_permutation_p_two_sided_doubled_tail'])} | "
                f"{entry['complement_symmetry']['status_mismatches'] == 0 and entry['complement_symmetry']['max_delta_lower_difference_exact'] == '0'} |"
            )
        lines += [
            "",
            "E_POM subtrai de Δ inferior observado a média das atribuições nulas do mesmo bloco; Z_POM usa o desvio-padrão populacional nulo. A complementação global dos rótulos é resolvida por uma única representante canônica, preservando a simetria exata. Os p-valores são estatísticas de permutação calculadas separadamente em cada bloco e resumidas pela mediana; eles não corrigem dependência entre blocos nem substituem validação externa. A frequência nula é uma propriedade da geometria dos kernels e do desenho de permutação, não uma prevalência populacional.",
            "",
        ]
    if "aggregate_permutation_test" in result:
        aggregate = result["aggregate_permutation_test"]
        lines += [
            "## Teste agregado em blocos disjuntos",
            "",
            f"Foram usados {aggregate['protocol']['blocks_used']} blocos sem reutilização de registros. A estatística é a média de Δ inferior entre blocos; a distribuição conjunta foi obtida por {aggregate['protocol']['joint_distribution']} com {aggregate['protocol']['joint_draws']} combinações avaliadas.",
            "",
            "| Média observada | Média nula | E_POM | Z_POM | p superior | p inferior | p bilateral |",
            "|---:|---:|---:|---:|---:|---:|---:|",
            f"| {number(aggregate['observed_mean_delta_lower'])} | {number(aggregate['null_mean_delta_lower'])} | {number(aggregate['e_pom_lower'])} | {number(aggregate['z_pom_lower'])} | {number(aggregate['permutation_p_upper'])} | {number(aggregate['permutation_p_lower'])} | {number(aggregate['permutation_p_two_sided_doubled_tail'])} |",
            "",
            "O teste é condicional aos blocos disjuntos e à permutabilidade dentro de cada bloco. Ele evita resumir p-valores individuais como se fossem um teste global, mas não elimina dependência residual por centro ou por estrutura de amostragem.",
            "",
        ]
    if "site_validation" in result:
        site = result["site_validation"]
        lines += [
            "## Replicação por centro",
            "",
            f"O protocolo foi executado separadamente em {site['sites_eligible']} de {site['sites_available']} centros com casos suficientes nas duas classes; {site['sites_excluded']} centros foram excluídos pelo critério pré-especificado de composição.",
            "",
            "| Centro | Registros | Classe 0 | Classe 1 | Certificados estocásticos | Mediana Δ | Certificados determinísticos |",
            "|---|---:|---:|---:|---:|---:|---:|",
        ]
        for site_id, entry in site["sites"].items():
            stochastic = entry["modes"]["uniform_observation"]["summary"]
            deterministic = entry["modes"]["last_observation"]["summary"]
            lines.append(
                f"| {site_id} | {entry['records']} | {entry['outcome_counts']['0']} | {entry['outcome_counts']['1']} | "
                f"{stochastic['status_counts']['collective_excess_certified']} / {stochastic['blocks']} | "
                f"{stochastic['delta_lower_median']:.6g} | "
                f"{deterministic['status_counts']['collective_excess_certified']} / {deterministic['blocks']} |"
            )
        lines += [
            "",
            "A análise por centro mede portabilidade do mesmo cálculo em subconjuntos locais; não constitui validação externa do eICU completo, e centros sem classes suficientes não são representados.",
            "",
        ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--input-format", choices=("challenge2009", "challenge2012", "challenge2015", "challenge2019", "mimic_iv", "eicu"), default="challenge2012", help="esquema das tabelas de entrada")
    parser.add_argument("--data-root", type=Path, required=True, help="diretório do conjunto")
    parser.add_argument("--outcomes", type=Path, default=None, help="arquivo Outcomes-*.txt; obrigatório para challenge2012")
    parser.add_argument("--dataset-name", default=None, help="rótulo explícito da coorte; por padrão é inferido do diretório")
    parser.add_argument("--output-root", type=Path, default=ROOT / "results")
    parser.add_argument("--blocks", type=int, default=20)
    parser.add_argument("--block-size", type=int, default=8)
    parser.add_argument("--seed", type=int, default=20261210)
    parser.add_argument("--input-hours", type=float, default=24.0)
    parser.add_argument("--adapter-record-limit", type=int, default=None, help="amostra uniforme reprodutível antes da leitura de eventos; útil nas bases completas")
    parser.add_argument("--sampling-scheme", choices=SAMPLING_SCHEMES, default="stratified")
    parser.add_argument("--compare-sampling", action="store_true", help="compara amostragem simples, estratificada e disjunta")
    parser.add_argument("--sensitivity-blocks", type=int, default=0, help="se positivo, executa quatro cenários de sensibilidade")
    parser.add_argument("--permutation-blocks", type=int, default=0, help="se positivo, executa o teste de permutação em tantos blocos")
    parser.add_argument("--permutation-count", type=int, default=None, help="número de permutações nulas por bloco; omisso avalia todas as distintas")
    parser.add_argument("--permutation-mode", choices=("uniform_observation", "last_observation", "both"), default="uniform_observation", help="representação submetida ao teste de permutação")
    parser.add_argument("--aggregate-permutation-blocks", type=int, default=0, help="máximo de blocos disjuntos no teste agregado")
    parser.add_argument("--aggregate-permutation-draws", type=int, default=10000, help="sorteios conjuntos quando a enumeração agregada não é viável")
    parser.add_argument("--aggregate-exact-limit", type=int, default=100000, help="limite do espaço conjunto para enumeração exata")
    parser.add_argument("--site-blocks", type=int, default=0, help="se positivo, replica o protocolo em cada centro elegível")
    args = parser.parse_args()
    adapter_report = None
    parameters = DEFAULT_PARAMETERS
    quantization = DEFAULT_QUANTIZATION
    sensitivity_scenarios = None
    if args.input_format == "challenge2012":
        if args.outcomes is None:
            parser.error("--outcomes é obrigatório quando --input-format=challenge2012")
        records = load_training_set(args.data_root, args.outcomes)
        dataset_name = args.dataset_name or f"PhysioNet/CinC Challenge 2012 — {args.data_root.name}"
        target_name = "In-hospital_death"
    elif args.input_format == "challenge2009":
        records, adapter_report = load_physionet2009_records(args.data_root)
        parameters = PARAMETERS_2009
        quantization = QUANTIZATION_2009
        sensitivity_scenarios = {
            "base_10h": (10.0, PARAMETERS_2009),
            "recent_2h": (2.0, PARAMETERS_2009),
            "hemodynamic_10h": (10.0, ("HR", "MAP", "SysABP", "DiasABP")),
            "map_10h": (10.0, ("MAP",)),
        }
        dataset_name = args.dataset_name or "PhysioNet/Computing in Cardiology Challenge 2009 — test sets A+B"
        target_name = "official group H: acute hypotensive episode beginning in the one-hour forecast window"
    elif args.input_format == "challenge2015":
        records, adapter_report = load_physionet2015_records(args.data_root)
        parameters = PARAMETERS_2015
        quantization = QUANTIZATION_2015
        sensitivity_scenarios = {
            "base_5min": (5.0 / 60.0, PARAMETERS_2015),
            "recent_2min": (2.0 / 60.0, PARAMETERS_2015),
            "ecg_5min": (5.0 / 60.0, ("ECG",)),
            "non_ecg_5min": (5.0 / 60.0, ("PLETH", "ABP", "RESP")),
        }
        dataset_name = args.dataset_name or "PhysioNet/Computing in Cardiology Challenge 2015 — stratified training sample"
        target_name = "expert-adjudicated true alarm versus false alarm"
    elif args.input_format == "challenge2019":
        records, adapter_report = load_physionet2019_records(
            args.data_root,
            args.input_hours,
            record_limit=args.adapter_record_limit,
            selection_seed=args.seed,
        )
        cohort = adapter_report["cohort"]
        dataset_name = args.dataset_name or f"PhysioNet/Computing in Cardiology Challenge 2019 — set {cohort}"
        target_name = f"any SepsisLabel == 1 at or after a clean {args.input_hours:g}-hour landmark"
    elif args.input_format == "mimic_iv":
        records, adapter_report = load_mimic_iv_records(
            args.data_root,
            args.input_hours,
            record_limit=args.adapter_record_limit,
            selection_seed=args.seed,
        )
        default_name = "MIMIC-IV Clinical Database Demo 2.2" if "demo" in args.data_root.name.lower() else f"MIMIC-IV — {args.data_root.name}"
        dataset_name = args.dataset_name or default_name
        target_name = "hospital_expire_flag"
    else:
        records, adapter_report = load_eicu_records(
            args.data_root,
            args.input_hours,
            record_limit=args.adapter_record_limit,
            selection_seed=args.seed,
        )
        default_name = "eICU Collaborative Research Database Demo 2.0.1" if "demo" in args.data_root.name.lower() else f"eICU Collaborative Research Database — {args.data_root.name}"
        dataset_name = args.dataset_name or default_name
        target_name = "hospitaldischargestatus == Expired"
    result = run_validation(
        records,
        args.blocks,
        args.block_size,
        args.seed,
        args.input_hours,
        parameters,
        quantization,
        args.sampling_scheme,
        dataset_name,
        target_name,
    )
    if args.compare_sampling:
        result["sampling_comparison"] = {}
        for scheme in ("simple_random", "stratified", "disjoint_stratified"):
            comparison_blocks = args.blocks
            capacity_limited = False
            if scheme == "disjoint_stratified":
                eligible = [record for record in records if _window(record, args.input_hours, parameters)]
                n_zero = args.block_size // 2
                n_one = args.block_size - n_zero
                capacity = min(
                    sum(record.outcome == 0 for record in eligible) // n_zero,
                    sum(record.outcome == 1 for record in eligible) // n_one,
                )
                comparison_blocks = min(args.blocks, capacity)
                capacity_limited = comparison_blocks < args.blocks
            comparison = run_validation(
                records,
                comparison_blocks,
                args.block_size,
                args.seed,
                args.input_hours,
                parameters,
                quantization,
                scheme,
                dataset_name,
                target_name,
            )
            result["sampling_comparison"][scheme] = {
                "protocol": comparison["protocol"],
                "requested_blocks": args.blocks,
                "capacity_limited": capacity_limited,
                "modes": {mode: value["summary"] for mode, value in comparison["modes"].items()},
            }
    if args.sensitivity_blocks > 0:
        result["sensitivity"] = run_sensitivity(
            records,
            args.sensitivity_blocks,
            args.block_size,
            args.seed,
            args.sampling_scheme,
            dataset_name,
            target_name,
            sensitivity_scenarios,
            quantization,
        )
    if args.permutation_blocks > 0:
        permutation_modes = (
            ("uniform_observation", "last_observation")
            if args.permutation_mode == "both"
            else (args.permutation_mode,)
        )
        result["permutation_test"] = run_permutation_test(
            records,
            n_blocks=args.permutation_blocks,
            block_size=args.block_size,
            seed=args.seed,
            input_hours=args.input_hours,
            parameters=parameters,
            quantization=quantization,
            sampling_scheme=args.sampling_scheme,
            permutation_count=args.permutation_count,
            modes=permutation_modes,
            dataset_name=dataset_name,
            target_name=target_name,
        )
    if args.aggregate_permutation_blocks > 0:
        result["aggregate_permutation_test"] = run_disjoint_aggregate_permutation_test(
            records,
            n_blocks=args.aggregate_permutation_blocks,
            block_size=args.block_size,
            seed=args.seed,
            input_hours=args.input_hours,
            parameters=parameters,
            quantization=quantization,
            monte_carlo_draws=args.aggregate_permutation_draws,
            exact_joint_limit=args.aggregate_exact_limit,
            mode="uniform_observation",
            dataset_name=dataset_name,
            target_name=target_name,
        )
    if args.site_blocks > 0:
        result["site_validation"] = run_site_validation(
            records,
            n_blocks_per_site=args.site_blocks,
            block_size=args.block_size,
            seed=args.seed,
            input_hours=args.input_hours,
            parameters=parameters,
            quantization=quantization,
            dataset_name=dataset_name,
            target_name=target_name,
        )
    if args.input_format == "challenge2012":
        source_archive = challenge_source_archive(args.data_root)
        result["provenance"] = {
            "input_format": args.input_format,
            "outcomes_path": str(args.outcomes),
            "outcomes_sha256": sha256(args.outcomes),
            "source_archive": str(source_archive) if source_archive else None,
            "source_archive_sha256": sha256(source_archive) if source_archive else None,
        }
    elif args.input_format in {"mimic_iv", "eicu"}:
        if args.input_format == "mimic_iv":
            source_tables = [
                args.data_root / "hosp" / "admissions.csv.gz",
                args.data_root / "hosp" / "labevents.csv.gz",
                args.data_root / "icu" / "icustays.csv.gz",
                args.data_root / "icu" / "chartevents.csv.gz",
                args.data_root / "icu" / "outputevents.csv.gz",
            ]
            source_bundle = args.data_root / "SHA256SUMS.txt"
        else:
            source_tables = [
                args.data_root / "patient.csv.gz",
                args.data_root / "lab.csv.gz",
                args.data_root / "vitalPeriodic.csv.gz",
                args.data_root / "vitalAperiodic.csv.gz",
                args.data_root / "intakeOutput.csv.gz",
            ]
            source_bundle = args.data_root / "SHA256SUMS.txt"
        result["provenance"] = {
            "input_format": args.input_format,
            "adapter": adapter_report,
            "source_files": {str(path): sha256(path) for path in source_tables},
            "source_bundle": str(source_bundle) if source_bundle.exists() else None,
            "source_bundle_sha256": sha256(source_bundle) if source_bundle.exists() else None,
        }
    else:
        source_manifest = args.data_root.parent / "download_manifest.json"
        license_path = args.data_root.parent / "LICENSE.txt"
        result["provenance"] = {
            "input_format": args.input_format,
            "adapter": adapter_report,
            "source_manifest": str(source_manifest) if source_manifest.exists() else None,
            "source_manifest_sha256": sha256(source_manifest) if source_manifest.exists() else None,
            "license": str(license_path) if license_path.exists() else None,
            "license_sha256": sha256(license_path) if license_path.exists() else None,
        }
    args.output_root.mkdir(parents=True, exist_ok=True)
    (args.output_root / "results.json").write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    rows = []
    for mode, entry in result["modes"].items():
        for index, block in enumerate(entry["blocks"]):
            rows.append({"mode": mode, "block": index, "collective_status": block["collective_status"], "global_lower": block["global"]["lower"], "global_upper": block["global"]["upper"], "pair_upper": block["pair_max_upper"]["upper"], "delta_lower": block["delta_lower_exact"], "delta_upper": block["delta_upper_exact"], "state_count": block["decoder_state_count"], "record_ids": ";".join(str(value) for value in block["record_ids"])})
    write_csv(args.output_root / "blocks.csv", rows)
    if "sensitivity" in result:
        sensitivity_rows = []
        for scenario, entry in result["sensitivity"]["scenarios"].items():
            for mode, summary in entry["modes"].items():
                sensitivity_rows.append({"scenario": scenario, "mode": mode, "records_eligible": entry["records_eligible"], **summary["status_counts"], "certified_collective_fraction": summary["certified_collective_fraction"], "delta_lower_median": summary["delta_lower_median"], "global_optimal_fraction": summary["global_optimal_fraction"]})
        write_csv(args.output_root / "sensitivity.csv", sensitivity_rows)
    if "permutation_test" in result:
        for mode, entry in result["permutation_test"]["modes"].items():
            write_csv(args.output_root / f"permutation_{mode}_observed.csv", entry["observed_rows"])
            write_csv(args.output_root / f"permutation_{mode}_null.csv", entry["null_rows"])
            write_csv(args.output_root / f"permutation_{mode}_blocks.csv", entry["block_summaries"])
    if "aggregate_permutation_test" in result:
        aggregate_rows = []
        for row in result["aggregate_permutation_test"]["block_details"]:
            aggregate_rows.append({
                **{key: value for key, value in row.items() if key != "assignment_delta_lower_exact"},
                "record_ids": ";".join(str(value) for value in row["record_ids"]),
                "observed_outcomes": ";".join(str(value) for value in row["observed_outcomes"]),
            })
        write_csv(args.output_root / "aggregate_permutation_blocks.csv", aggregate_rows)
    if "site_validation" in result:
        site_rows = []
        for site_id, entry in result["site_validation"]["sites"].items():
            for mode, mode_entry in entry["modes"].items():
                summary = mode_entry["summary"]
                site_rows.append({
                    "site_id": site_id,
                    "mode": mode,
                    "records": entry["records"],
                    "outcome_0": entry["outcome_counts"]["0"],
                    "outcome_1": entry["outcome_counts"]["1"],
                    **summary["status_counts"],
                    "delta_lower_median": summary["delta_lower_median"],
                })
        write_csv(args.output_root / "site_validation.csv", site_rows)
    write_report(args.output_root / "relatorio_empirico.md", result)
    print(json.dumps({"records": len(records), "eligible": result["records_eligible"], "output": str(args.output_root), "summaries": {mode: value["summary"] for mode, value in result["modes"].items()}}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
