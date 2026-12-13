# Auditoria minimax de representações hemodinâmicas em bases clínicas públicas

## Resumo

Este estudo executa um piloto de ponta a ponta em duas bases públicas de demonstração. O alvo individual é a proporção das medições registradas de pressão arterial média não invasiva abaixo de 65 mmHg nas primeiras 24 horas. Quatro pacotes de seis horas, cada um com duas estatísticas e uma contagem, são submetidos a um canal de perda independente com probabilidade 1/4 por pacote. O risco minimax é certificado com limites racionais e comparado entre 46 representações de custo lógico nominal idêntico.

O resultado principal do piloto é negativo: a biblioteca de representações não alterou o risco de desenvolvimento, e a estratégia orientada por testemunhas não superou o comparador convencional. Nos blocos examinados, a máscara totalmente vazia foi a única sobreposição; quando ela foi removida por condicionamento, o risco desapareceu em todos os blocos de controle. Os demos validam execução, contratos e controles, mas não sustentam inferência clínica ou confirmatória.

## Desenho e contrato observacional

A unidade individual é a primeira internação que satisfaz idade adulta, permanência mínima de 24 horas, pelo menos oito medições válidas e cobertura dos quatro intervalos de seis horas. O MIMIC aplica `charttime` na janela e `storetime` até o corte de 24 horas. O eICU Demo fornece `observationoffset`, mas não relógio de disponibilidade; seus resultados são, portanto, retrospectivos e não equivalem ao contrato estrito do MIMIC. Valores entre 20 e 200 mmHg foram usados como filtro técnico de plausibilidade do piloto, sem reivindicação de validação clínica definitiva.

| Fonte | Elegíveis | Alvo médio | Alvos positivos | Contrato de disponibilidade |
|---|---:|---:|---:|---|
| MIMIC Demo | 49 | 0.218864 | 34 | corte estrito por `storetime` |
| eICU Demo | 1165 | 0.155991 | 780 | indisponível; apenas `observationoffset` |

O alvo mede proporção de registros abaixo do limiar, não duração de hipotensão, carga temporal ou indicação terapêutica.

### Qualidade do materializado

| Fonte | Linhas retidas | Duplicatas exatas retidas | Pacientes afetados | Mudança máxima do alvo após deduplicação | Contagens saturadas |
|---|---:|---:|---:|---:|---:|
| MIMIC Demo | 1268 | 0 | 0 | 0.000000 | 0 |
| eICU Demo | 62503 | 55 | 24 | 0.008627 | 0 |

A análise principal preserva cada linha-fonte porque o alvo foi definido sobre observações registradas. Como sensibilidade de qualidade, a deduplicação por mesmo tempo e mesmo valor afetaria 24 pacientes no eICU Demo, alteraria o alvo de 15 e produziria mudança absoluta máxima de 0,008627; nenhum deles perderia elegibilidade. Essa regra não foi aplicada depois de observar resultados.

## Representações e canal

Foram enumeradas dez duplas globais entre média, mediana, mínimo, máximo e última observação, além de 36 substituições em um único intervalo em relação a média + última observação. Cada pacote contém duas estatísticas quantizadas em 8 bits e uma contagem em 8 bits; a máscara usa 4 bits, totalizando 100 bits lógicos nominais. Em C1, cada uma das 16 máscaras possui probabilidade racional conhecida e o receptor observa a máscara.

## Busca no desenvolvimento

| Grupo | Estratégia | Configuração escolhida | Risco médio inferior | Risco médio superior |
|---|---|---|---:|---:|
| G0 | fixed_conventional | `G0_conventional:mean+last` | 0.001199 | 0.001199 |
| G1 | fixed_domain_reference | `G1_clinical_reference:mean+minimum` | 0.001199 | 0.001199 |
| G2 | random_search | `global:maximum+last` | 0.001199 | 0.001199 |
| G3 | ridge_validation_mae_alpha_0.01 | `global:median+minimum` | 0.001199 | 0.001199 |
| G4 | direct_minimax_fixed_order | `global:maximum+last` | 0.001199 | 0.001199 |
| G5 | witness_prioritized_minimax | `global:maximum+last` | 0.001199 | 0.001199 |
| G6 | random_subfamilies_matched_size | `global:maximum+last` | 0.001199 | 0.001199 |
| G7 | fixed_dual_prior_priority | `global:maximum+last` | 0.001199 | 0.001199 |
| G8 | exhaustive_minimax_reference | `global:maximum+last` | 0.001199 | 0.001199 |

As configurações escolhidas por desempate não representam vitórias científicas: todos os riscos minimax de desenvolvimento foram iguais dentro dos certificados. G8 é a referência exaustiva e confirma que nenhuma das 46 alternativas reduz o objetivo nesse piloto.

## Auditoria minimax

| Conjunto | Configuração | Blocos | Risco global médio | Pior par médio | Excesso coletivo certificado |
|---|---|---:|---:|---:|---:|
| Teste interno | G0 | 1 | 0.001052 | 0.001052 | 0 |
| Teste interno | G5 | 1 | 0.001052 | 0.001052 | 0 |
| Externo demo | G0 | 32 | 0.000890 | 0.000890 | 0 |
| Externo demo | G5 | 32 | 0.000890 | 0.000890 | 0 |

No teste interno, a diferença conservadora média G0 − G5 foi 0.000000. No externo demo, foi 0.000000; o bootstrap percentil descritivo de 95% foi [0.000000, 0.000000]. Esses intervalos quantificam apenas a variação entre os blocos públicos selecionados, não validade populacional.

## Perfil e controles de mecanismo

O perfil exaustivo foi calculado em um bloco de oito históricos com 255 subproblemas. A ordem crítica foi 2, com status `exact`.

| Ordem | Limite inferior | Limite superior | Testemunha por índices locais |
|---:|---:|---:|---|
| 1 | 0 | 0 | [0] |
| 2 | 19/12288 | 19/12288 | [1, 5] |
| 3 | 19/12288 | 19/12288 | [1, 5] |
| 4 | 19/12288 | 19/12288 | [1, 5] |
| 5 | 19/12288 | 19/12288 | [1, 5] |
| 6 | 19/12288 | 19/12288 | [1, 5] |
| 7 | 19/12288 | 19/12288 | [1, 5] |
| 8 | 19/12288 | 19/12288 | [1, 5] |

Os controles distinguem três fenômenos: C0 verifica a identidade determinística e deve ter excesso coletivo zero; C1 preserva a máscara vazia; C1 condicionado remove essa máscara; o controle de sobreposição vazia mantém somente o estado ausente como interseção entre pacientes. A comparação entre eles mostra se um resultado depende de indisponibilidade total ou de colisões parciais efetivas.

| Canal | Risco interno G0 | Risco externo G0 (8 blocos) | Excesso coletivo nos controles |
|---|---:|---:|---:|
| `C0_all_packets` | 0.000000 | 0.000000 | 0 |
| `C1_independent_p_1_4` | 0.001052 | 0.000891 | 0 |
| `C1_conditioned_nonempty` | 0.000000 | 0.000000 | 0 |
| `empty_only_overlap_mass_1_256` | 0.001052 | 0.000891 | 0 |
| `independent_p_1/10` | 0.000027 | 0.000023 | 0 |
| `independent_p_2/5` | 0.006892 | 0.005838 | 0 |

Em todos os blocos primários analisados, as colunas não vazias foram privadas de um único histórico e a única coluna comum foi a máscara vazia, com massa q = 1/256. Para essa geometria, os suportes privados permitem erro zero fora do componente comum. Por convexidade, o componente comum tem risco exato q(max g − min g)/2, atingido pelo ponto médio dos alvos extremos. Logo S = O₂ e a ordem crítica é no máximo 2 quando o risco é positivo. Essa identidade analítica foi usada para remover dependência de tolerância numérica.

## Modelos treinados

Os recuperadores foram treinados apenas na partição de treino do MIMIC e ajustados pela validação. A esperança da perda foi calculada sobre as 16 máscaras, sem um único sorteio aleatório. Como o treino público é pequeno, os números abaixo são testes de integração, não estimativas estáveis de generalização.

| Representação | Modelo | MAE interno | MAE externo demo |
|---|---|---:|---:|
| G0 | training_median | 0.129260 | 0.146601 |
| G0 | ridge | 0.084395 | 0.097227 |
| G0 | hist_gradient_boosting | 0.093943 | 0.082720 |
| G0 | mlp | 0.097166 | 0.100918 |
| G5 | training_median | 0.129260 | 0.146601 |
| G5 | ridge | 0.088728 | 0.104043 |
| G5 | hist_gradient_boosting | 0.103830 | 0.108979 |
| G5 | mlp | 0.107982 | 0.110075 |

Ridge, boosting e MLP tiveram erro maior com G5 que com G0 tanto no teste interno quanto no demo externo; o controle por mediana, que ignora a entrada, permaneceu idêntico. Como G5 foi escolhido apenas por desempate entre riscos minimax iguais e as amostras de desenvolvimento são pequenas, esse padrão não demonstra dano causal, mas refuta qualquer alegação de benefício de IA neste piloto.

## Teste de especificidade relativo ao alvo

A permutação conjunta dos alvos, mantendo o kernel do primeiro bloco de desenvolvimento fixo, usou 999 repetições. O valor p de cauda superior foi 1.0000. A distribuição nula foi degenerada em Δ = 0, consequência da identidade S = O₂ para qualquer atribuição dos alvos nessa geometria. Esse controle testa associação entre alvos e kernel sob o protocolo, não aleatorização clínica.

## Interpretação

O piloto não encontrou evidência de que trocar estatísticas sob o codec proposto melhore a recuperabilidade minimax. A razão é estrutural: tuplas quantizadas de quatro intervalos foram específicas por paciente nos blocos analisados; a única colisão foi a máscara vazia, que independe da escolha das estatísticas. Nesse regime, a intervenção G5 não tem alavanca para reduzir o risco. O achado não refuta o formalismo minimax; ele falsifica, nos demos e nesse codec, a expectativa de benefício representacional mensurável pela estratégia proposta.

A análise também não testa o teorema especial de estrelas heterogêneas: os kernels clínicos não foram forçados a uma estrela e foram resolvidos pelo problema finito geral. Portanto, teoria de estrelas e piloto clínico permanecem componentes matematicamente compatíveis, mas empiricamente não ligados por este experimento.

## Limitações e próximos passos necessários

- Bases de demonstração não são coortes confirmatórias e podem ter seleção e densidade próprias.
- O eICU Demo não permite reproduzir o relógio de disponibilidade estrito.
- O filtro 20–200 mmHg e o limiar 65 mmHg precisam de revisão clínica antes de qualquer pré-registro.
- Um único bloco interno de teste impede inferência amostral útil no MIMIC Demo.
- A alta dimensionalidade do estado torna colisões parciais raras; alternativas científicas incluem quantização pré-especificada mais grossa, tarefas com estados partilhados por desenho ou canais de falha operacional baseados em evidência real.
- Modificar o codec após observar o teste invalidaria uma análise confirmatória; qualquer redesenho deve retornar ao desenvolvimento e ser congelado antes de novos dados.
- O piloto executou G4 em ordem fixa e G5 com pontuação auxiliar de testemunhas; os orçamentos de tempo e número total de subproblemas não foram igualados. Portanto, H4 sobre eficiência incremental não foi testada.
- A busca aleatória G2 usou uma única semente. Distribuições de desempenho entre repetições serão necessárias em estudo confirmatório.
- Utilidade clínica, impacto assistencial e transportabilidade populacional não foram demonstrados.

## Conclusão

A execução comprova que o pipeline pode materializar históricos, construir kernels racionais, certificar riscos, enumerar perfis, comparar estratégias e avaliar modelos sem inventar evidência clínica. O resultado substantivo é uma não superioridade clara da seleção por testemunhas no piloto público e uma dependência pronunciada da máscara vazia. A continuação responsável exige dados completos autorizados, contrato de disponibilidade harmonizado e pré-registro independente do teste.
