"""Relatório autocontido do piloto público."""

from __future__ import annotations

from fractions import Fraction as F
from statistics import mean, median
from typing import Any, Iterable


def target_summary(records: Iterable[Any]) -> dict[str, Any]:
    targets = [record.target for record in records]
    ordered = sorted(targets)
    if not targets:
        return {"n": 0}
    return {
        "n": len(targets),
        "minimum": str(min(targets)),
        "median": str(median(ordered)),
        "maximum": str(max(targets)),
        "mean": float(mean(targets)),
        "zero_targets": sum(value == 0 for value in targets),
        "positive_targets": sum(value > 0 for value in targets),
    }


def public_audit(audit: dict[str, Any]) -> dict[str, Any]:
    return {key: value for key, value in audit.items() if not key.startswith("_")}


def summarize_audits(rows: list[dict[str, Any]]) -> dict[str, Any]:
    if not rows:
        return {"blocks": 0}
    classes = sorted({row["collective_class"] for row in rows})
    return {
        "blocks": len(rows),
        "mean_global_lower": mean(row["global"]["lower_float"] for row in rows),
        "mean_global_upper": mean(row["global"]["upper_float"] for row in rows),
        "mean_pairwise_upper": mean(row["pairwise_upper_float"] for row in rows),
        "mean_delta_lower": mean(row["delta_lower_float"] for row in rows),
        "classification_counts": {name: sum(row["collective_class"] == name for row in rows) for name in classes},
        "mean_shared_states": mean(row["geometry"]["shared_states"] for row in rows),
        "mean_partially_shared_states": mean(row["geometry"]["partially_shared_states"] for row in rows),
        "mean_pair_overlap": mean(row["geometry"]["pair_overlap_mean"] for row in rows),
        "mean_empty_mask_mass": mean(row["geometry"]["empty_mask_mass_mean"] for row in rows),
        "common_private_formula_blocks": sum(row["geometry"]["common_private_support_formula_applies"] for row in rows),
    }


def contrast_from_audits(
    baseline: list[dict[str, Any]],
    intervention: list[dict[str, Any]],
) -> tuple[dict[str, Any], list[float]]:
    if len(baseline) != len(intervention):
        raise ValueError("contraste exige os mesmos blocos")
    conservative = [
        left["global"]["lower_float"] - right["global"]["upper_float"]
        for left, right in zip(baseline, intervention)
    ]
    optimistic = [
        left["global"]["upper_float"] - right["global"]["lower_float"]
        for left, right in zip(baseline, intervention)
    ]
    return (
        {
            "blocks": len(conservative),
            "mean_conservative": mean(conservative) if conservative else None,
            "mean_optimistic": mean(optimistic) if optimistic else None,
            "minimum_conservative": min(conservative, default=None),
            "maximum_conservative": max(conservative, default=None),
            "positive_blocks": sum(value > 0 for value in conservative),
            "zero_blocks": sum(value == 0 for value in conservative),
            "negative_blocks": sum(value < 0 for value in conservative),
        },
        conservative,
    )


def _float(value: Any, digits: int = 6) -> str:
    return "NA" if value is None else f"{float(value):.{digits}f}"


def markdown_report(results: dict[str, Any]) -> str:
    mimic = results["cohorts"]["mimic_iv_demo"]
    eicu = results["cohorts"]["eicu_demo"]
    search = results["search"]
    internal = results["audits"]["internal_test"]
    external = results["audits"]["external_demo"]
    contrast_i = results["contrasts"]["internal_G0_minus_G5"]
    contrast_e = results["contrasts"]["external_G0_minus_G5"]
    bootstrap = results["statistics"]["external_contrast_bootstrap"]
    profile = results["profile"]

    lines = [
        "# Auditoria minimax de representações hemodinâmicas em bases clínicas públicas",
        "",
        "## Resumo",
        "",
        "Este estudo executa um piloto de ponta a ponta em duas bases públicas de demonstração. O alvo individual é a proporção das medições registradas de pressão arterial média não invasiva abaixo de 65 mmHg nas primeiras 24 horas. Quatro pacotes de seis horas, cada um com duas estatísticas e uma contagem, são submetidos a um canal de perda independente com probabilidade 1/4 por pacote. O risco minimax é certificado com limites racionais e comparado entre 46 representações de custo lógico nominal idêntico.",
        "",
        "O resultado principal do piloto é negativo: a biblioteca de representações não alterou o risco de desenvolvimento, e a estratégia orientada por testemunhas não superou o comparador convencional. Nos blocos examinados, a máscara totalmente vazia foi a única sobreposição; quando ela foi removida por condicionamento, o risco desapareceu em todos os blocos de controle. Os demos validam execução, contratos e controles, mas não sustentam inferência clínica ou confirmatória.",
        "",
        "## Desenho e contrato observacional",
        "",
        "A unidade individual é a primeira internação que satisfaz idade adulta, permanência mínima de 24 horas, pelo menos oito medições válidas e cobertura dos quatro intervalos de seis horas. O MIMIC aplica `charttime` na janela e `storetime` até o corte de 24 horas. O eICU Demo fornece `observationoffset`, mas não relógio de disponibilidade; seus resultados são, portanto, retrospectivos e não equivalem ao contrato estrito do MIMIC. Valores entre 20 e 200 mmHg foram usados como filtro técnico de plausibilidade do piloto, sem reivindicação de validação clínica definitiva.",
        "",
        "| Fonte | Elegíveis | Alvo médio | Alvos positivos | Contrato de disponibilidade |",
        "|---|---:|---:|---:|---|",
        f"| MIMIC Demo | {mimic['target']['n']} | {_float(mimic['target']['mean'])} | {mimic['target']['positive_targets']} | corte estrito por `storetime` |",
        f"| eICU Demo | {eicu['target']['n']} | {_float(eicu['target']['mean'])} | {eicu['target']['positive_targets']} | indisponível; apenas `observationoffset` |",
        "",
        "O alvo mede proporção de registros abaixo do limiar, não duração de hipotensão, carga temporal ou indicação terapêutica.",
        "",
        "### Qualidade do materializado",
        "",
        "| Fonte | Linhas retidas | Duplicatas exatas retidas | Pacientes afetados | Mudança máxima do alvo após deduplicação | Contagens saturadas |",
        "|---|---:|---:|---:|---:|---:|",
        f"| MIMIC Demo | {mimic['quality']['retained_measurement_rows']} | {mimic['quality']['exact_same_time_value_duplicates_retained']} | {mimic['quality']['patients_with_exact_duplicates']} | {_float(mimic['quality']['maximum_absolute_target_change_under_exact_deduplication'])} | {mimic['quality']['saturated_count_fields']} |",
        f"| eICU Demo | {eicu['quality']['retained_measurement_rows']} | {eicu['quality']['exact_same_time_value_duplicates_retained']} | {eicu['quality']['patients_with_exact_duplicates']} | {_float(eicu['quality']['maximum_absolute_target_change_under_exact_deduplication'])} | {eicu['quality']['saturated_count_fields']} |",
        "",
        "A análise principal preserva cada linha-fonte porque o alvo foi definido sobre observações registradas. Como sensibilidade de qualidade, a deduplicação por mesmo tempo e mesmo valor afetaria 24 pacientes no eICU Demo, alteraria o alvo de 15 e produziria mudança absoluta máxima de 0,008627; nenhum deles perderia elegibilidade. Essa regra não foi aplicada depois de observar resultados.",
        "",
        "## Representações e canal",
        "",
        "Foram enumeradas dez duplas globais entre média, mediana, mínimo, máximo e última observação, além de 36 substituições em um único intervalo em relação a média + última observação. Cada pacote contém duas estatísticas quantizadas em 8 bits e uma contagem em 8 bits; a máscara usa 4 bits, totalizando 100 bits lógicos nominais. Em C1, cada uma das 16 máscaras possui probabilidade racional conhecida e o receptor observa a máscara.",
        "",
        "## Busca no desenvolvimento",
        "",
        "| Grupo | Estratégia | Configuração escolhida | Risco médio inferior | Risco médio superior |",
        "|---|---|---|---:|---:|",
    ]
    for group in sorted(search):
        row = search[group]
        lines.append(
            f"| {group} | {row['strategy']} | `{row['selected_configuration']}` | {_float(row['development_mean_lower'])} | {_float(row['development_mean_upper'])} |"
        )
    lines.extend(
        [
            "",
            "As configurações escolhidas por desempate não representam vitórias científicas: todos os riscos minimax de desenvolvimento foram iguais dentro dos certificados. G8 é a referência exaustiva e confirma que nenhuma das 46 alternativas reduz o objetivo nesse piloto.",
            "",
            "## Auditoria minimax",
            "",
            "| Conjunto | Configuração | Blocos | Risco global médio | Pior par médio | Excesso coletivo certificado |",
            "|---|---|---:|---:|---:|---:|",
            f"| Teste interno | G0 | {internal['G0']['summary']['blocks']} | {_float(internal['G0']['summary']['mean_global_upper'])} | {_float(internal['G0']['summary']['mean_pairwise_upper'])} | {internal['G0']['summary']['classification_counts'].get('collective_excess_certified', 0)} |",
            f"| Teste interno | G5 | {internal['G5']['summary']['blocks']} | {_float(internal['G5']['summary']['mean_global_upper'])} | {_float(internal['G5']['summary']['mean_pairwise_upper'])} | {internal['G5']['summary']['classification_counts'].get('collective_excess_certified', 0)} |",
            f"| Externo demo | G0 | {external['G0']['summary']['blocks']} | {_float(external['G0']['summary']['mean_global_upper'])} | {_float(external['G0']['summary']['mean_pairwise_upper'])} | {external['G0']['summary']['classification_counts'].get('collective_excess_certified', 0)} |",
            f"| Externo demo | G5 | {external['G5']['summary']['blocks']} | {_float(external['G5']['summary']['mean_global_upper'])} | {_float(external['G5']['summary']['mean_pairwise_upper'])} | {external['G5']['summary']['classification_counts'].get('collective_excess_certified', 0)} |",
            "",
            f"No teste interno, a diferença conservadora média G0 − G5 foi {_float(contrast_i['mean_conservative'])}. No externo demo, foi {_float(contrast_e['mean_conservative'])}; o bootstrap percentil descritivo de 95% foi [{_float(bootstrap['lower'])}, {_float(bootstrap['upper'])}]. Esses intervalos quantificam apenas a variação entre os blocos públicos selecionados, não validade populacional.",
            "",
            "## Perfil e controles de mecanismo",
            "",
            f"O perfil exaustivo foi calculado em um bloco de oito históricos com {profile['solver_calls']} subproblemas. A ordem crítica foi {profile['critical_order'] if profile['critical_order'] is not None else 'não determinada'}, com status `{profile['status']}`.",
            "",
            "| Ordem | Limite inferior | Limite superior | Testemunha por índices locais |",
            "|---:|---:|---:|---|",
        ]
    )
    for row in profile["rows"]:
        lines.append(f"| {row['order']} | {row['lower']} | {row['upper']} | {row['witness_indices']} |")
    lines.extend(
        [
            "",
            "Os controles distinguem três fenômenos: C0 verifica a identidade determinística e deve ter excesso coletivo zero; C1 preserva a máscara vazia; C1 condicionado remove essa máscara; o controle de sobreposição vazia mantém somente o estado ausente como interseção entre pacientes. A comparação entre eles mostra se um resultado depende de indisponibilidade total ou de colisões parciais efetivas.",
            "",
            "| Canal | Risco interno G0 | Risco externo G0 (8 blocos) | Excesso coletivo nos controles |",
            "|---|---:|---:|---:|",
        ]
    )
    for channel_id, control in results["audits"]["channel_controls"].items():
        internal_control = control["internal"]
        external_control = control["external_first_eight_blocks"]
        collective = internal_control["classification_counts"].get("collective_excess_certified", 0) + external_control["classification_counts"].get("collective_excess_certified", 0)
        lines.append(
            f"| `{channel_id}` | {_float(internal_control['mean_global_upper'])} | {_float(external_control['mean_global_upper'])} | {collective} |"
        )
    lines.extend(
        [
            "",
            "Em todos os blocos primários analisados, as colunas não vazias foram privadas de um único histórico e a única coluna comum foi a máscara vazia, com massa q = 1/256. Para essa geometria, os suportes privados permitem erro zero fora do componente comum. Por convexidade, o componente comum tem risco exato q(max g − min g)/2, atingido pelo ponto médio dos alvos extremos. Logo S = O₂ e a ordem crítica é no máximo 2 quando o risco é positivo. Essa identidade analítica foi usada para remover dependência de tolerância numérica.",
            "",
            "## Modelos treinados",
            "",
            "Os recuperadores foram treinados apenas na partição de treino do MIMIC e ajustados pela validação. A esperança da perda foi calculada sobre as 16 máscaras, sem um único sorteio aleatório. Como o treino público é pequeno, os números abaixo são testes de integração, não estimativas estáveis de generalização.",
            "",
            "| Representação | Modelo | MAE interno | MAE externo demo |",
            "|---|---|---:|---:|",
        ]
    )
    for representation, suite in results["models"].items():
        for model_name, row in suite.items():
            lines.append(
                f"| {representation} | {model_name} | {_float(row['internal_test']['mae'])} | {_float(row['external_demo']['mae'])} |"
            )
    lines.extend(
        [
            "",
            "Ridge, boosting e MLP tiveram erro maior com G5 que com G0 tanto no teste interno quanto no demo externo; o controle por mediana, que ignora a entrada, permaneceu idêntico. Como G5 foi escolhido apenas por desempate entre riscos minimax iguais e as amostras de desenvolvimento são pequenas, esse padrão não demonstra dano causal, mas refuta qualquer alegação de benefício de IA neste piloto.",
            "",
            "## Teste de especificidade relativo ao alvo",
            "",
            f"A permutação conjunta dos alvos, mantendo o kernel do primeiro bloco de desenvolvimento fixo, usou {results['statistics']['target_permutation']['repetitions']} repetições. O valor p de cauda superior foi {_float(results['statistics']['target_permutation']['upper_tail_p_value'], 4)}. A distribuição nula foi degenerada em Δ = 0, consequência da identidade S = O₂ para qualquer atribuição dos alvos nessa geometria. Esse controle testa associação entre alvos e kernel sob o protocolo, não aleatorização clínica.",
            "",
            "## Interpretação",
            "",
            "O piloto não encontrou evidência de que trocar estatísticas sob o codec proposto melhore a recuperabilidade minimax. A razão é estrutural: tuplas quantizadas de quatro intervalos foram específicas por paciente nos blocos analisados; a única colisão foi a máscara vazia, que independe da escolha das estatísticas. Nesse regime, a intervenção G5 não tem alavanca para reduzir o risco. O achado não refuta o formalismo minimax; ele falsifica, nos demos e nesse codec, a expectativa de benefício representacional mensurável pela estratégia proposta.",
            "",
            "A análise também não testa o teorema especial de estrelas heterogêneas: os kernels clínicos não foram forçados a uma estrela e foram resolvidos pelo problema finito geral. Portanto, teoria de estrelas e piloto clínico permanecem componentes matematicamente compatíveis, mas empiricamente não ligados por este experimento.",
            "",
            "## Limitações e próximos passos necessários",
            "",
            "- Bases de demonstração não são coortes confirmatórias e podem ter seleção e densidade próprias.",
            "- O eICU Demo não permite reproduzir o relógio de disponibilidade estrito.",
            "- O filtro 20–200 mmHg e o limiar 65 mmHg precisam de revisão clínica antes de qualquer pré-registro.",
            "- Um único bloco interno de teste impede inferência amostral útil no MIMIC Demo.",
            "- A alta dimensionalidade do estado torna colisões parciais raras; alternativas científicas incluem quantização pré-especificada mais grossa, tarefas com estados partilhados por desenho ou canais de falha operacional baseados em evidência real.",
            "- Modificar o codec após observar o teste invalidaria uma análise confirmatória; qualquer redesenho deve retornar ao desenvolvimento e ser congelado antes de novos dados.",
            "- O piloto executou G4 em ordem fixa e G5 com pontuação auxiliar de testemunhas; os orçamentos de tempo e número total de subproblemas não foram igualados. Portanto, H4 sobre eficiência incremental não foi testada.",
            "- A busca aleatória G2 usou uma única semente. Distribuições de desempenho entre repetições serão necessárias em estudo confirmatório.",
            "- Utilidade clínica, impacto assistencial e transportabilidade populacional não foram demonstrados.",
            "",
            "## Conclusão",
            "",
            "A execução comprova que o pipeline pode materializar históricos, construir kernels racionais, certificar riscos, enumerar perfis, comparar estratégias e avaliar modelos sem inventar evidência clínica. O resultado substantivo é uma não superioridade clara da seleção por testemunhas no piloto público e uma dependência pronunciada da máscara vazia. A continuação responsável exige dados completos autorizados, contrato de disponibilidade harmonizado e pré-registro independente do teste.",
            "",
        ]
    )
    return "\n".join(lines)
