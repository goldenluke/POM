# Validação empírica do POM — PhysioNet/Computing in Cardiology Challenge 2009 — test sets A+B

## Escopo

A análise usa registros reais do conjunto identificado no protocolo e o alvo binário `official group H: acute hypotensive episode beginning in the one-hour forecast window`. A entrada é a janela declarada no protocolo; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 8; registros distintos: 8; registros reutilizados em mais de um bloco: 0; máximo de aparições de um registro: 1; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 1 | 1 | 0 | 0 | 0.000 | 0.0388906 |
| last_observation | 1 | 0 | 1 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Teste agregado em blocos disjuntos

Foram usados 4 blocos sem reutilização de registros. A estatística é a média de Δ inferior entre blocos; a distribuição conjunta foi obtida por Monte Carlo com 10000 combinações avaliadas.

| Média observada | Média nula | E_POM | Z_POM | p superior | p inferior | p bilateral |
|---:|---:|---:|---:|---:|---:|---:|
| 0.0691484 | 0.0647362 | 0.00441228 | 0.456775 | 0.320368 | 0.679732 | 0.640736 |

O teste é condicional aos blocos disjuntos e à permutabilidade dentro de cada bloco. Ele evita resumir p-valores individuais como se fossem um teste global, mas não elimina dependência residual por centro ou por estrutura de amostragem.
