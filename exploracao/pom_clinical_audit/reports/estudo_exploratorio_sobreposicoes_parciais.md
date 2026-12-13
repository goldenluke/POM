# Identificação exploratória de um codec com sobreposição parcial real

## Resumo

Este estudo procura uma representação longitudinal na qual diferentes registros possam produzir o mesmo estado mesmo quando um, dois ou três dos quatro pacotes temporais ainda estão disponíveis. A seleção do codec utiliza exclusivamente geometria dos kernels — estados compartilhados, massas de suporte e custo lógico — sem consultar o alvo. Após o congelamento, o risco minimax, o excesso coletivo e o perfil são calculados no desenvolvimento e replicados em dois conjuntos externos.

O estudo é exploratório. Os conjuntos já estavam disponíveis no ambiente e não constituem coortes clínicas prospectivamente reservadas. Nenhum resultado é denominado validação confirmatória ou utilidade clínica.

## Fontes e elegibilidade

| Conjunto | Arquivos | Elegíveis | PAM abaixo de 65 — média do alvo | Uso |
|---|---:|---:|---:|---|
| SET A | 4000 | 1597 | 0.209452 | seleção geométrica e desenvolvimento |
| SET B | 4000 | 1579 | 0.193936 | replicação externa exploratória |
| SET C | 4000 | 1550 | 0.215202 | replicação externa exploratória |

A unidade é o registro do desafio, não um paciente longitudinalmente deduplicado. O relógio é retrospectivo e não representa disponibilidade real em um sistema clínico.

## Grade congelada e seleção sem alvo

Foram avaliados 300 codecs na grade completa. A análise primária restringiu-se a 60 alternativas com quatro intervalos de seis horas, posição temporal preservada e máscara observável. 58 satisfizeram os critérios geométricos mínimos.

O ranking, congelado antes da avaliação do alvo, maximiza sucessivamente massa parcial compartilhada, sobreposição pareada parcial e número de estados parcialmente compartilhados; depois minimiza massa exclusiva e custo. Não há termo dependente de alvo no ranking.

| Posição | Codec | Bits | Massa parcial | Sobreposição parcial pareada | Massa exclusiva | Fração distinta em C0 |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `h6:q10:mean:count-omit:ordered` | 36 | 0.188347 | 0.035784 | 0.807747 | 0.968750 |
| 2 | `h6:q10:minimum:count-omit:ordered` | 36 | 0.184433 | 0.035908 | 0.811661 | 0.978516 |
| 3 | `h6:q5:mean:count-omit:ordered` | 36 | 0.076286 | 0.012706 | 0.919807 | 0.992188 |
| 4 | `h6:q10:mean:count-categorical:ordered` | 48 | 0.075806 | 0.013700 | 0.920288 | 0.992188 |
| 5 | `h6:q10:minimum:count-categorical:ordered` | 48 | 0.070930 | 0.013844 | 0.925163 | 1.000000 |
| 6 | `h6:q5:minimum:count-omit:ordered` | 36 | 0.060631 | 0.010686 | 0.935463 | 0.998047 |
| 7 | `h6:q10:mean+minimum:count-omit:ordered` | 68 | 0.051933 | 0.009044 | 0.944160 | 0.998047 |
| 8 | `h6:q10:mean+last:count-omit:ordered` | 68 | 0.040077 | 0.006814 | 0.956017 | 0.998047 |
| 9 | `h6:q5:minimum:count-categorical:ordered` | 48 | 0.029274 | 0.005166 | 0.966820 | 1.000000 |
| 10 | `h6:q5:mean:count-categorical:ordered` | 48 | 0.028679 | 0.004676 | 0.967415 | 1.000000 |

## Codec congelado

O codec selecionado foi `h6:q10:mean:count-omit:ordered`: quatro médias de seis horas, quantização em 10 mmHg, contagem omitida, posição preservada e máscara explícita. Seu payload informacional nominal é 36 bits; preenchimento fixo poderia igualar o transporte a 100 bits sem acrescentar informação.

Na seleção geométrica, a massa parcial média passou de zero no codec original para 0.188347; a sobreposição pareada parcial média foi 0.035784. A massa exclusiva permaneceu 0.807747, portanto o codec não colapsou todos os históricos em um único estado.

| Pacotes recebidos | Estados parcialmente compartilhados por bloco | Massa parcial média |
|---:|---:|---:|
| 1 | 9.250000 | 0.036049 |
| 2 | 7.750000 | 0.074432 |
| 3 | 2.140625 | 0.058090 |
| 4 | 0.250000 | 0.019775 |

## Resultados minimax após o congelamento

| Fonte | Codec | Blocos | Risco global | Pior par | Delta inferior | Excesso certificado | Inconclusivo |
|---|---|---:|---:|---:|---:|---:|---:|
| development | baseline | 32 | 0.001178 | 0.001178 | 0.000000 | 0 | 0 |
| development | selected | 32 | 0.026403 | 0.025016 | 0.001387 | 17 | 0 |
| external_b | baseline | 64 | 0.001164 | 0.001164 | 0.000000 | 0 | 0 |
| external_b | selected | 64 | 0.024375 | 0.023851 | 0.000523 | 24 | 0 |
| external_c | baseline | 64 | 0.001305 | 0.001301 | 0.000004 | 1 | 0 |
| external_c | selected | 64 | 0.034457 | 0.033841 | 0.000616 | 25 | 0 |

O codec original é incluído como controle de alta identificação. A comparação de risco entre os codecs não é uma comparação de igual informação: o codec selecionado é deliberadamente mais compacto. O estimando principal deste estudo é a existência e a transportabilidade geométrica da sobreposição parcial, não superioridade preditiva.

A compactação aumentou substancialmente o risco global: ela não constitui uma intervenção benéfica de recuperação. Seu papel é transformar um experimento antes trivial em um teste identificável de obstruções coletivas.

### Incerteza entre blocos

| Fonte | Delta coletivo médio | IC bootstrap descritivo de 95% |
|---|---:|---:|
| development | 0.001387 | [0.000773, 0.002078] |
| external_b | 0.000523 | [0.000318, 0.000746] |
| external_c | 0.000616 | [0.000351, 0.000935] |

## Perfis e controles de mecanismo

No bloco pré-especificado 1, a primeira obstrução estritamente coletiva ocorreu na ordem `3`; a ordem crítica global, na qual o perfil atingiu o risco da família completa, foi `4`. O status do perfil foi `exact`.

| Ordem | Limite inferior | Limite superior |
|---:|---:|---:|
| 1 | 0 | 0 |
| 2 | 77/13824 | 77/13824 |
| 3 | 673/96768 | 673/96768 |
| 4 | 731/96768 | 731/96768 |
| 5 | 731/96768 | 731/96768 |
| 6 | 731/96768 | 731/96768 |
| 7 | 731/96768 | 731/96768 |
| 8 | 731/96768 | 731/96768 |

| Fonte | Canal | Risco global | Pior par | Delta inferior | Excesso certificado |
|---|---|---:|---:|---:|---:|
| development | `C0_all_packets` | 0.002604 | 0.002604 | 0.000000 | 0 |
| development | `C1_independent_p_1_4` | 0.020070 | 0.018925 | 0.001144 | 8 |
| development | `C1_conditioned_nonempty` | 0.019632 | 0.018554 | 0.001077 | 8 |
| development | `empty_only_mass_1/256` | 0.003615 | 0.003615 | 0.000000 | 0 |
| external_b | `C0_all_packets` | 0.005568 | 0.005568 | 0.000000 | 0 |
| external_b | `C1_independent_p_1_4` | 0.020479 | 0.019762 | 0.000717 | 9 |
| external_b | `C1_conditioned_nonempty` | 0.019994 | 0.019316 | 0.000678 | 8 |
| external_b | `empty_only_mass_1/256` | 0.006704 | 0.006704 | 0.000000 | 0 |
| external_c | `C0_all_packets` | 0.020843 | 0.020843 | 0.000000 | 0 |
| external_c | `C1_independent_p_1_4` | 0.036057 | 0.035587 | 0.000470 | 5 |
| external_c | `C1_conditioned_nonempty` | 0.035770 | 0.035269 | 0.000501 | 6 |
| external_c | `empty_only_mass_1/256` | 0.021618 | 0.021618 | 0.000000 | 0 |

## Especificidade relativa ao alvo

A permutação condicional manteve o kernel do primeiro bloco fixo e utilizou 999 permutações. O delta inferior observado foi `1/504` e o valor p de cauda superior foi 0.1690. Esse teste avalia a relação entre alvos e geometria; não representa randomização clínica.

O valor p não fornece evidência de que a magnitude observada seja incomum sob outras atribuições dos mesmos alvos ao kernel. Portanto, os certificados demonstram coletividade matemática para as famílias avaliadas, mas não especificidade clínica do alinhamento entre geometria e alvo.

## Interpretação científica

A modificação produziu obstruções coletivas certificadas fora do estado totalmente vazio. Isso demonstra que o problema geral pode tornar-se genuinamente coletivo quando o codec cria estados parcialmente compartilhados. Não demonstra que o mecanismo ocorra naturalmente em prontuários: a quantização e a remoção da contagem foram decisões experimentais.

A posição temporal e a máscara foram preservadas; assim, o resultado não depende de ocultá-las. A intervenção decisiva foi reduzir cada pacote a uma média quantizada em 10 mmHg e omitir a contagem. Essa escolha é operacionalmente implementável, mas agressiva, e deve ser julgada como hipótese de engenharia, não descrição de um sistema clínico existente.

## Limitações

- A probabilidade de perda de pacote é um cenário controlado, não uma estimativa do processo de aquisição.
- Os conjuntos externos foram reservados dentro desta execução, mas já existiam no ambiente e podem ter sido usados em trabalhos anteriores; a replicação não é confirmatória.
- O codec foi escolhido para maximizar sobreposição geométrica. Isso testa identificabilidade do formalismo, não desempenho clínico.
- A contagem foi removida e a quantização é grossa; ambos podem eliminar informação útil para outras tarefas.
- Não foram treinados modelos clínicos neste estágio. Primeiro era necessário demonstrar que o problema minimax deixou de ser trivial.
- Qualquer avaliação confirmatória futura exige nova fonte não consultada, codec já congelado e canal de disponibilidade empiricamente fundamentado.

## Conclusão

O codec congelado produziu sobreposição parcial com um, dois e três pacotes presentes e excesso coletivo certificado em 17/32 blocos de desenvolvimento, 24/64 do conjunto B e 25/64 do conjunto C. O fenômeno persistiu após excluir a máscara vazia em 8/16, 8/16 e 6/16 blocos, respectivamente. Isso resolve a questão de identificabilidade matemática neste protocolo, mas não estabelece especificidade clínica: a permutação do alvo não rejeitou o nulo e a interpretação permanece restrita ao codec e ao canal declarados.
