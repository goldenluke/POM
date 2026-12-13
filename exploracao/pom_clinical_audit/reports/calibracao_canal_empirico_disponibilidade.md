# Calibração de um canal empírico de disponibilidade para auditoria minimax longitudinal

## Resumo

Este estudo substitui a perda independente de pacotes por uma distribuição conjunta de máscaras estimada exclusivamente a partir de horários observados de aquisição e armazenamento. O codec, a regra de completude do pacote, a tolerância temporal e a partição são fixados sem consultar o alvo. A análise usa uma fonte pública de demonstração já examinada anteriormente; por isso constitui calibração metodológica, não confirmação externa ou validação clínica.

Com tolerância primária de 60 minutos, o canal foi estimado em 25 históricos e aplicado a 24 históricos não usados na estimação, organizados em 3 blocos disjuntos. O canal conjunto e seu produto de marginais são comparados ao controle determinístico. A adequação da fórmula de estrelas é avaliada por projeção explícita e por uma cota em variação total.

## Contrato observacional

A unidade é a primeira internação adulta elegível por paciente. O alvo é a proporção das medições registradas de pressão arterial média não invasiva abaixo de 65 mmHg nas primeiras 24 horas. Cada um dos quatro pacotes de seis horas é considerado disponível quando todas as observações válidas que o compõem foram armazenadas até o fim do respectivo intervalo acrescido da tolerância. `storetime` é tratado apenas como proxy operacional de persistência, não como prova de visibilidade clínica.

Foram materializados 49 históricos, com 1312 eventos associados a horários de armazenamento. A mediana do atraso foi 25.000000 minutos, o percentil 90 foi 109.000000 e houve 1 atraso negativo, preservado e contabilizado como anomalia da fonte.

## Estimação do canal sem alvo

Na calibração, a tolerância primária produziu 18 máscaras completas, 7 máscaras parciais não vazias e 0 máscaras vazias. A distância em variação total entre as distribuições de máscaras da calibração e da avaliação foi 0.220000. A distância entre a distribuição conjunta e o produto de suas marginais foi 0.082688; esse número quantifica a dependência entre perdas que seria apagada por uma hipótese de Bernoulli independente.

| Máscara | Massa racional | Massa decimal |
|---|---:|---:|
| `0111` | 3/25 | 0.120000 |
| `1010` | 1/25 | 0.040000 |
| `1011` | 1/25 | 0.040000 |
| `1101` | 2/25 | 0.080000 |
| `1111` | 18/25 | 0.720000 |

## Auditoria minimax na partição de avaliação

| Canal | Blocos | Risco global médio | Pior par médio | Excesso médio | Blocos com excesso coletivo |
|---|---:|---:|---:|---:|---:|
| `empirical_joint` | 3 | 0.004311 | 0.003963 | 0.000348 | 1 |
| `independent_marginals` | 3 | 0.004837 | 0.004539 | 0.000298 | 1 |
| `deterministic_full` | 3 | 0.000000 | 0.000000 | 0.000000 | 0 |

A amostra de avaliação é pequena e já pertence a uma fonte consultada. Os valores acima verificam a execução do canal observado e dos controles, mas não são estimativas confirmatórias de frequência populacional.

## Perfil exato

No primeiro bloco, o perfil foi resolvido com status `exact` e ordem crítica global `3`.

| Ordem | Risco inferior | Risco superior |
|---:|---:|---:|
| 1 | 0 | 0 |
| 2 | 1/125 | 1/125 |
| 3 | 26/2875 | 26/2875 |
| 4 | 26/2875 | 26/2875 |
| 5 | 26/2875 | 26/2875 |
| 6 | 26/2875 | 26/2875 |
| 7 | 26/2875 | 26/2875 |
| 8 | 26/2875 | 26/2875 |

## Ponte entre o kernel geral e a estrela

A família completa não admite sequer a projeção estrutural declarada: nenhuma linha possui suporte suficiente para uma estrela completa. A maior subfamília projetável cobriu 6/8 históricos e escolheu a linha original 3 como centro.

Na subfamília efetivamente projetada, o maior resíduo linha a linha foi TV = `1` e `1` da massa central foi retida nos átomos foliares atribuídos. A fórmula fechada da estrela projetada coincidiu com o solucionador geral: `true`.

A cota uniforme para a alteração de qualquer risco de subfamília foi `12/25`. Foram verificadas 63 subfamílias e a maior diferença observada foi `787/23500`; a desigualdade foi satisfeita: `true`.

Na subfamília projetada, a cota é vacuosa para transferência quantitativa do risco: o raio de estabilidade é pelo menos tão grande quanto a escala do risco observado. Portanto, a estrela fornece um controle matemático válido, mas não uma aproximação empírica informativa da família completa. O resultado central continua sendo obtido pelo POM finito geral.

## Especificidade do alinhamento com o alvo

A permutação condicional do primeiro bloco utilizou 199 repetições e produziu valor p de cauda superior 0.1050. Esse cálculo é diagnóstico e não tem poder confirmatório nesta amostra.

## Sensibilidade à tolerância temporal

| Tolerância (min) | TV calibração–avaliação | Máscaras parciais na calibração | Risco global | Excesso coletivo |
|---:|---:|---:|---:|---:|
| 0 | 0.510000 | 19 | 0.112294 | 0.002407 |
| 15 | 0.388333 | 18 | 0.038430 | 0.000000 |
| 30 | 0.385000 | 13 | 0.014518 | 0.000155 |
| 60 | 0.220000 | 7 | 0.004311 | 0.000348 |
| 120 | 0.120000 | 4 | 0.002442 | 0.000000 |
| 240 | 0.041667 | 0 | 0.000000 | 0.000000 |

## Limitações e decisão confirmatória

- A fonte é uma demonstração pequena e já consultada; não há alegação de confirmação externa.
- `storetime` mede persistência registrada, não necessariamente disponibilidade para uma decisão clínica.
- O canal é uma distribuição marginal comum de máscaras e não modela dependência entre atraso e gravidade individual.
- A regra exige completude de todos os eventos do pacote; outras semânticas operacionais precisam ser pré-especificadas, não escolhidas pelo resultado.
- O codec permanece deliberadamente grosseiro e não é apresentado como melhora de recuperação.
- A projeção em estrela é construtiva e não globalmente ótima; resíduos grandes impedem transferência empírica forte.

Uma execução confirmatória requer uma fonte ou período não consultado, identidade no nível do paciente, relógio de disponibilidade, pelo menos 800 pacientes elegíveis em 100 blocos disjuntos e congelamento anterior dos alvos. Se qualquer condição falhar, o protocolo determina interrupção sem reclassificar a análise como confirmatória.

## Conclusão

A perda de pacotes pode ser substituída por um canal conjunto estimado de horários observados sem consultar o alvo. Isso remove a hipótese de independência artificial no estágio de calibração. A ponte para estrelas também pode ser auditada numericamente, mas sua utilidade depende do resíduo: uma cota correta e vacuosa não converte um kernel geral em evidência para a classe de estrelas. A confirmação científica permanece pendente de uma fonte genuinamente independente.
