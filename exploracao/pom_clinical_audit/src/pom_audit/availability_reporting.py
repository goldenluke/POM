"""Relatório autocontido da calibração do canal de disponibilidade."""

from __future__ import annotations

from typing import Any


def _f(value: Any, digits: int = 6) -> str:
    return "NA" if value is None else f"{float(value):.{digits}f}"


def markdown(results: dict[str, Any]) -> str:
    primary = results["channels"]["primary"]
    audits = results["audits"]
    bridge = results["star_bridge"]
    profile = results["profile"]
    permutation = results["target_permutation"]
    lines = [
        "# Calibração de um canal empírico de disponibilidade para auditoria minimax longitudinal",
        "",
        "## Resumo",
        "",
        "Este estudo substitui a perda independente de pacotes por uma distribuição conjunta de máscaras estimada exclusivamente a partir de horários observados de aquisição e armazenamento. O codec, a regra de completude do pacote, a tolerância temporal e a partição são fixados sem consultar o alvo. A análise usa uma fonte pública de demonstração já examinada anteriormente; por isso constitui calibração metodológica, não confirmação externa ou validação clínica.",
        "",
        f"Com tolerância primária de {results['configuration']['primary_grace_minutes']} minutos, o canal foi estimado em {results['partitions']['calibration_records']} históricos e aplicado a {results['partitions']['evaluation_records']} históricos não usados na estimação, organizados em {results['partitions']['evaluation_blocks']} blocos disjuntos. O canal conjunto e seu produto de marginais são comparados ao controle determinístico. A adequação da fórmula de estrelas é avaliada por projeção explícita e por uma cota em variação total.",
        "",
        "## Contrato observacional",
        "",
        "A unidade é a primeira internação adulta elegível por paciente. O alvo é a proporção das medições registradas de pressão arterial média não invasiva abaixo de 65 mmHg nas primeiras 24 horas. Cada um dos quatro pacotes de seis horas é considerado disponível quando todas as observações válidas que o compõem foram armazenadas até o fim do respectivo intervalo acrescido da tolerância. `storetime` é tratado apenas como proxy operacional de persistência, não como prova de visibilidade clínica.",
        "",
        f"Foram materializados {results['cohort']['availability_records']} históricos, com {results['availability']['all_records']['events']} eventos associados a horários de armazenamento. A mediana do atraso foi {_f(results['availability']['all_records']['delay_minutes_median'])} minutos, o percentil 90 foi {_f(results['availability']['all_records']['delay_minutes_p90'])} e houve {results['availability']['all_records']['negative_delays']} atraso negativo, preservado e contabilizado como anomalia da fonte.",
        "",
        "## Estimação do canal sem alvo",
        "",
        f"Na calibração, a tolerância primária produziu {primary['calibration_summary']['full_masks']} máscaras completas, {primary['calibration_summary']['partial_nonempty_masks']} máscaras parciais não vazias e {primary['calibration_summary']['empty_masks']} máscaras vazias. A distância em variação total entre as distribuições de máscaras da calibração e da avaliação foi {_f(primary['calibration_evaluation_tv'])}. A distância entre a distribuição conjunta e o produto de suas marginais foi {_f(primary['joint_independent_tv'])}; esse número quantifica a dependência entre perdas que seria apagada por uma hipótese de Bernoulli independente.",
        "",
        "| Máscara | Massa racional | Massa decimal |",
        "|---|---:|---:|",
    ]
    for mask, row in primary["distribution"].items():
        lines.append(f"| `{mask}` | {row['mass']} | {_f(row['mass_float'])} |")
    lines.extend(
        [
            "",
            "## Auditoria minimax na partição de avaliação",
            "",
            "| Canal | Blocos | Risco global médio | Pior par médio | Excesso médio | Blocos com excesso coletivo |",
            "|---|---:|---:|---:|---:|---:|",
        ]
    )
    for name in ("empirical_joint", "independent_marginals", "deterministic_full"):
        row = audits[name]["summary"]
        count = row.get("classification_counts", {}).get("collective_excess_certified", 0)
        lines.append(
            f"| `{name}` | {row['blocks']} | {_f(row.get('mean_global_upper'))} | {_f(row.get('mean_pairwise_upper'))} | {_f(row.get('mean_delta_lower'))} | {count} |"
        )
    lines.extend(
        [
            "",
            "A amostra de avaliação é pequena e já pertence a uma fonte consultada. Os valores acima verificam a execução do canal observado e dos controles, mas não são estimativas confirmatórias de frequência populacional.",
            "",
            "## Perfil exato",
            "",
            f"No primeiro bloco, o perfil foi resolvido com status `{profile['status']}` e ordem crítica global `{profile['critical_order']}`.",
            "",
            "| Ordem | Risco inferior | Risco superior |",
            "|---:|---:|---:|",
        ]
    )
    for row in profile["rows"]:
        lines.append(f"| {row['order']} | {row['lower']} | {row['upper']} |")
    lines.extend(
        [
            "",
            "## Ponte entre o kernel geral e a estrela",
            "",
            (
                f"A família completa não admite sequer a projeção estrutural declarada: {bridge['projection']['structural_obstruction']}. A maior subfamília projetável cobriu {len(bridge['projection']['original_indices'])}/8 históricos e escolheu a linha original {bridge['projection']['center_index']} como centro."
                if not bridge["projection"]["full_family"]
                else f"A família completa admitiu a projeção construtiva, que escolheu a linha {bridge['projection']['center_index']} como centro."
            ),
            "",
            f"Na subfamília efetivamente projetada, o maior resíduo linha a linha foi TV = `{bridge['projection']['max_total_variation']}` e `{bridge['projection']['center_mass_retained']}` da massa central foi retida nos átomos foliares atribuídos. A fórmula fechada da estrela projetada coincidiu com o solucionador geral: `{str(bridge['formula_matches_general_solver']).lower()}`.",
            "",
            f"A cota uniforme para a alteração de qualquer risco de subfamília foi `{bridge['stability']['risk_radius']}`. Foram verificadas {bridge['stability']['subsets_checked']} subfamílias e a maior diferença observada foi `{bridge['stability']['maximum_observed_risk_difference']}`; a desigualdade foi satisfeita: `{str(bridge['stability']['bound_verified']).lower()}`.",
            "",
        ]
    )
    if bridge["stability"]["risk_radius_float"] >= results["audits"]["empirical_joint"]["summary"]["mean_global_upper"]:
        lines.append(
            "Na subfamília projetada, a cota é vacuosa para transferência quantitativa do risco: o raio de estabilidade é pelo menos tão grande quanto a escala do risco observado. Portanto, a estrela fornece um controle matemático válido, mas não uma aproximação empírica informativa da família completa. O resultado central continua sendo obtido pelo POM finito geral."
        )
    else:
        lines.append(
            "Na subfamília projetada, o raio é menor que a escala do risco observado, de modo que a estrela fornece uma aproximação quantitativa potencialmente informativa apenas para os históricos cobertos, ainda condicionada ao procedimento construtivo declarado."
        )
    lines.extend(
        [
            "",
            "## Especificidade do alinhamento com o alvo",
            "",
            f"A permutação condicional do primeiro bloco utilizou {permutation['repetitions']} repetições e produziu valor p de cauda superior {_f(permutation['upper_tail_p_value'], 4)}. Esse cálculo é diagnóstico e não tem poder confirmatório nesta amostra.",
            "",
            "## Sensibilidade à tolerância temporal",
            "",
            "| Tolerância (min) | TV calibração–avaliação | Máscaras parciais na calibração | Risco global | Excesso coletivo |",
            "|---:|---:|---:|---:|---:|",
        ]
    )
    for row in results["sensitivity"]:
        lines.append(
            f"| {row['grace_minutes']} | {_f(row['calibration_evaluation_tv'])} | {row['calibration_summary']['partial_nonempty_masks']} | {_f(row['audit_summary']['mean_global_upper'])} | {_f(row['audit_summary']['mean_delta_lower'])} |"
        )
    lines.extend(
        [
            "",
            "## Limitações e decisão confirmatória",
            "",
            "- A fonte é uma demonstração pequena e já consultada; não há alegação de confirmação externa.",
            "- `storetime` mede persistência registrada, não necessariamente disponibilidade para uma decisão clínica.",
            "- O canal é uma distribuição marginal comum de máscaras e não modela dependência entre atraso e gravidade individual.",
            "- A regra exige completude de todos os eventos do pacote; outras semânticas operacionais precisam ser pré-especificadas, não escolhidas pelo resultado.",
            "- O codec permanece deliberadamente grosseiro e não é apresentado como melhora de recuperação.",
            "- A projeção em estrela é construtiva e não globalmente ótima; resíduos grandes impedem transferência empírica forte.",
            "",
            "Uma execução confirmatória requer uma fonte ou período não consultado, identidade no nível do paciente, relógio de disponibilidade, pelo menos 800 pacientes elegíveis em 100 blocos disjuntos e congelamento anterior dos alvos. Se qualquer condição falhar, o protocolo determina interrupção sem reclassificar a análise como confirmatória.",
            "",
            "## Conclusão",
            "",
            "A perda de pacotes pode ser substituída por um canal conjunto estimado de horários observados sem consultar o alvo. Isso remove a hipótese de independência artificial no estágio de calibração. A ponte para estrelas também pode ser auditada numericamente, mas sua utilidade depende do resíduo: uma cota correta e vacuosa não converte um kernel geral em evidência para a classe de estrelas. A confirmação científica permanece pendente de uma fonte genuinamente independente.",
            "",
        ]
    )
    return "\n".join(lines)
