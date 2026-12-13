"""Relatório do estudo exploratório de sobreposição parcial."""

from __future__ import annotations

from typing import Any


def _f(value: Any, digits: int = 6) -> str:
    return "NA" if value is None else f"{float(value):.{digits}f}"


def markdown(results: dict[str, Any]) -> str:
    selected = results["frozen_codec"]["codec"]
    geometry = results["frozen_codec"]["selection_geometry"]
    lines = [
        "# Identificação exploratória de um codec com sobreposição parcial real",
        "",
        "## Resumo",
        "",
        "Este estudo procura uma representação longitudinal na qual diferentes registros possam produzir o mesmo estado mesmo quando um, dois ou três dos quatro pacotes temporais ainda estão disponíveis. A seleção do codec utiliza exclusivamente geometria dos kernels — estados compartilhados, massas de suporte e custo lógico — sem consultar o alvo. Após o congelamento, o risco minimax, o excesso coletivo e o perfil são calculados no desenvolvimento e replicados em dois conjuntos externos.",
        "",
        "O estudo é exploratório. Os conjuntos já estavam disponíveis no ambiente e não constituem coortes clínicas prospectivamente reservadas. Nenhum resultado é denominado validação confirmatória ou utilidade clínica.",
        "",
        "## Fontes e elegibilidade",
        "",
        "| Conjunto | Arquivos | Elegíveis | PAM abaixo de 65 — média do alvo | Uso |",
        "|---|---:|---:|---:|---|",
    ]
    for name in ("set_a", "set_b", "set_c"):
        cohort = results["cohorts"][name]
        use = "seleção geométrica e desenvolvimento" if name == "set_a" else "replicação externa exploratória"
        lines.append(
            f"| {name.replace('_', ' ').upper()} | {cohort['flow']['record_files']} | {cohort['target']['n']} | {_f(cohort['target']['mean'])} | {use} |"
        )
    lines.extend(
        [
            "",
            "A unidade é o registro do desafio, não um paciente longitudinalmente deduplicado. O relógio é retrospectivo e não representa disponibilidade real em um sistema clínico.",
            "",
            "## Grade congelada e seleção sem alvo",
            "",
            f"Foram avaliados {results['grid']['total_codecs']} codecs na grade completa. A análise primária restringiu-se a {results['grid']['primary_candidates']} alternativas com quatro intervalos de seis horas, posição temporal preservada e máscara observável. {results['grid']['geometry_eligible']} satisfizeram os critérios geométricos mínimos.",
            "",
            "O ranking, congelado antes da avaliação do alvo, maximiza sucessivamente massa parcial compartilhada, sobreposição pareada parcial e número de estados parcialmente compartilhados; depois minimiza massa exclusiva e custo. Não há termo dependente de alvo no ranking.",
            "",
            "| Posição | Codec | Bits | Massa parcial | Sobreposição parcial pareada | Massa exclusiva | Fração distinta em C0 |",
            "|---:|---|---:|---:|---:|---:|---:|",
        ]
    )
    for index, row in enumerate(results["grid"]["top_geometry"], 1):
        lines.append(
            f"| {index} | `{row['codec']}` | {int(row['payload_bits'])} | {_f(row['partial_mass_mean'])} | {_f(row['pair_partial_overlap_mean'])} | {_f(row['exclusive_mass_mean'])} | {_f(row['deterministic_distinct_fraction'])} |"
        )
    lines.extend(
        [
            "",
            "## Codec congelado",
            "",
            f"O codec selecionado foi `{selected['identifier']}`: quatro médias de seis horas, quantização em {selected['quantization_mm_hg']} mmHg, contagem omitida, posição preservada e máscara explícita. Seu payload informacional nominal é {selected['nominal_payload_bits']} bits; preenchimento fixo poderia igualar o transporte a 100 bits sem acrescentar informação.",
            "",
            f"Na seleção geométrica, a massa parcial média passou de zero no codec original para {_f(geometry['partial_mass_mean'])}; a sobreposição pareada parcial média foi {_f(geometry['pair_partial_overlap_mean'])}. A massa exclusiva permaneceu {_f(geometry['exclusive_mass_mean'])}, portanto o codec não colapsou todos os históricos em um único estado.",
            "",
            "| Pacotes recebidos | Estados parcialmente compartilhados por bloco | Massa parcial média |",
            "|---:|---:|---:|",
            f"| 1 | {_f(geometry['partial_states_received_1'])} | {_f(geometry['partial_mass_received_1'])} |",
            f"| 2 | {_f(geometry['partial_states_received_2'])} | {_f(geometry['partial_mass_received_2'])} |",
            f"| 3 | {_f(geometry['partial_states_received_3'])} | {_f(geometry['partial_mass_received_3'])} |",
            f"| 4 | {_f(geometry['partial_states_received_4'])} | {_f(geometry['partial_mass_received_4'])} |",
            "",
            "## Resultados minimax após o congelamento",
            "",
            "| Fonte | Codec | Blocos | Risco global | Pior par | Delta inferior | Excesso certificado | Inconclusivo |",
            "|---|---|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for scope in ("development", "external_b", "external_c"):
        for label in ("baseline", "selected"):
            row = results["audits"][scope][label]["summary"]
            counts = row.get("classification_counts", {})
            lines.append(
                f"| {scope} | {label} | {row['blocks']} | {_f(row['mean_global_upper'])} | {_f(row['mean_pairwise_upper'])} | {_f(row['mean_delta_lower'])} | {counts.get('collective_excess_certified', 0)} | {counts.get('inconclusive_between_bounds', 0)} |"
            )
    lines.extend(
        [
            "",
            "O codec original é incluído como controle de alta identificação. A comparação de risco entre os codecs não é uma comparação de igual informação: o codec selecionado é deliberadamente mais compacto. O estimando principal deste estudo é a existência e a transportabilidade geométrica da sobreposição parcial, não superioridade preditiva.",
            "",
            "A compactação aumentou substancialmente o risco global: ela não constitui uma intervenção benéfica de recuperação. Seu papel é transformar um experimento antes trivial em um teste identificável de obstruções coletivas.",
            "",
            "### Incerteza entre blocos",
            "",
            "| Fonte | Delta coletivo médio | IC bootstrap descritivo de 95% |",
            "|---|---:|---:|",
        ]
    )
    for scope in ("development", "external_b", "external_c"):
        bootstrap = results["statistics"][f"{scope}_collective_delta_bootstrap"]
        lines.append(
            f"| {scope} | {_f(bootstrap['mean'])} | [{_f(bootstrap['lower'])}, {_f(bootstrap['upper'])}] |"
        )
    lines.extend(
        [
            "",
            "## Perfis e controles de mecanismo",
            "",
        ]
    )
    for index, profile in enumerate(results["profiles"], 1):
        pair_level = next(row["lower_float"] for row in profile["rows"] if row["order"] == 2)
        first_collective_order = next(
            (
                row["order"]
                for row in profile["rows"]
                if row["order"] > 2 and row["lower_float"] > pair_level
            ),
            None,
        )
        lines.append(
            f"No bloco pré-especificado {index}, a primeira obstrução estritamente coletiva ocorreu na ordem `{first_collective_order}`; a ordem crítica global, na qual o perfil atingiu o risco da família completa, foi `{profile['critical_order']}`. O status do perfil foi `{profile['status']}`."
        )
        lines.extend(
            [
                "",
                "| Ordem | Limite inferior | Limite superior |",
                "|---:|---:|---:|",
            ]
        )
        for row in profile["rows"]:
            lines.append(f"| {row['order']} | {row['lower']} | {row['upper']} |")
        lines.append("")
    lines.extend(
        [
            "| Fonte | Canal | Risco global | Pior par | Delta inferior | Excesso certificado |",
            "|---|---|---:|---:|---:|---:|",
        ]
    )
    for scope, channels in results["controls"].items():
        for channel, summary in channels.items():
            lines.append(
                f"| {scope} | `{channel}` | {_f(summary['mean_global_upper'])} | {_f(summary['mean_pairwise_upper'])} | {_f(summary['mean_delta_lower'])} | {summary.get('classification_counts', {}).get('collective_excess_certified', 0)} |"
            )
    permutation = results["statistics"]["target_permutation"]
    lines.extend(
        [
            "",
            "## Especificidade relativa ao alvo",
            "",
            f"A permutação condicional manteve o kernel do primeiro bloco fixo e utilizou {permutation['repetitions']} permutações. O delta inferior observado foi `{permutation['observed_delta_lower']}` e o valor p de cauda superior foi {_f(permutation['upper_tail_p_value'], 4)}. Esse teste avalia a relação entre alvos e geometria; não representa randomização clínica.",
            "",
            "O valor p não fornece evidência de que a magnitude observada seja incomum sob outras atribuições dos mesmos alvos ao kernel. Portanto, os certificados demonstram coletividade matemática para as famílias avaliadas, mas não especificidade clínica do alinhamento entre geometria e alvo.",
            "",
            "## Interpretação científica",
            "",
        ]
    )
    selected_counts = {
        scope: results["audits"][scope]["selected"]["summary"].get("classification_counts", {}).get("collective_excess_certified", 0)
        for scope in ("development", "external_b", "external_c")
    }
    conditioned_counts = {
        scope: results["controls"][scope]["C1_conditioned_nonempty"].get("classification_counts", {}).get("collective_excess_certified", 0)
        for scope in ("development", "external_b", "external_c")
    }
    if sum(selected_counts.values()) > 0:
        lines.append(
            "A modificação produziu obstruções coletivas certificadas fora do estado totalmente vazio. Isso demonstra que o problema geral pode tornar-se genuinamente coletivo quando o codec cria estados parcialmente compartilhados. Não demonstra que o mecanismo ocorra naturalmente em prontuários: a quantização e a remoção da contagem foram decisões experimentais."
        )
    else:
        lines.append(
            "A modificação criou sobreposição parcial real, mas não produziu excesso coletivo certificado. Portanto, compartilhar estados é condição geométrica relevante, mas não suficiente para obter ordem crítica superior a dois."
        )
    lines.extend(
        [
            "",
            "A posição temporal e a máscara foram preservadas; assim, o resultado não depende de ocultá-las. A intervenção decisiva foi reduzir cada pacote a uma média quantizada em 10 mmHg e omitir a contagem. Essa escolha é operacionalmente implementável, mas agressiva, e deve ser julgada como hipótese de engenharia, não descrição de um sistema clínico existente.",
            "",
            "## Limitações",
            "",
            "- A probabilidade de perda de pacote é um cenário controlado, não uma estimativa do processo de aquisição.",
            "- Os conjuntos externos foram reservados dentro desta execução, mas já existiam no ambiente e podem ter sido usados em trabalhos anteriores; a replicação não é confirmatória.",
            "- O codec foi escolhido para maximizar sobreposição geométrica. Isso testa identificabilidade do formalismo, não desempenho clínico.",
            "- A contagem foi removida e a quantização é grossa; ambos podem eliminar informação útil para outras tarefas.",
            "- Não foram treinados modelos clínicos neste estágio. Primeiro era necessário demonstrar que o problema minimax deixou de ser trivial.",
            "- Qualquer avaliação confirmatória futura exige nova fonte não consultada, codec já congelado e canal de disponibilidade empiricamente fundamentado.",
            "",
            "## Conclusão",
            "",
            f"O codec congelado produziu sobreposição parcial com um, dois e três pacotes presentes e excesso coletivo certificado em {selected_counts['development']}/32 blocos de desenvolvimento, {selected_counts['external_b']}/64 do conjunto B e {selected_counts['external_c']}/64 do conjunto C. O fenômeno persistiu após excluir a máscara vazia em {conditioned_counts['development']}/16, {conditioned_counts['external_b']}/16 e {conditioned_counts['external_c']}/16 blocos, respectivamente. Isso resolve a questão de identificabilidade matemática neste protocolo, mas não estabelece especificidade clínica: a permutação do alvo não rejeitou o nulo e a interpretação permanece restrita ao codec e ao canal declarados.",
            "",
        ]
    )
    return "\n".join(lines)
