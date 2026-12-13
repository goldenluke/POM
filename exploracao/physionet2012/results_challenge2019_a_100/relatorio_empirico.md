# Validação empírica do POM — PhysioNet/Computing in Cardiology Challenge 2019 — set A

## Escopo

A análise usa registros reais do conjunto identificado no protocolo e o alvo binário `any SepsisLabel == 1 at or after a clean 24-hour landmark`. A entrada é a janela declarada no protocolo; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 800; registros distintos: 730; registros reutilizados em mais de um bloco: 62; máximo de aparições de um registro: 3; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 100 | 100 | 0 | 0 | 0.010 | 0.063605 |
| last_observation | 100 | 0 | 100 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Sensibilidade

| Cenário | Protocolo | Positivos | Sem excesso | Inconclusivos | Mediana de Δ inferior |
|---|---|---:|---:|---:|---:|
| base_24h | uniform_observation | 20 | 0 | 0 | 0.0770555 |
| base_24h | last_observation | 0 | 20 | 0 | 0 |
| base_6h | uniform_observation | 18 | 2 | 0 | 0.0621906 |
| base_6h | last_observation | 0 | 20 | 0 | 0 |
| vitals_24h | uniform_observation | 20 | 0 | 0 | 0.0760071 |
| vitals_24h | last_observation | 0 | 20 | 0 | 0 |
| renal_24h | uniform_observation | 10 | 10 | 0 | 0.0138889 |
| renal_24h | last_observation | 0 | 20 | 0 | 0 |

A sensibilidade usa sementes deslocadas por cenário e os mesmos critérios de certificação. Ela foi implementada para verificar estabilidade, não para substituir uma validação externa independente.

## Comparação de amostragem

| Esquema | Protocolo | Blocos | Registros distintos | Blocos homogêneos | Certificados | Sem excesso | Inconclusivos |
|---|---|---:|---:|---:|---:|---:|---:|
| simple_random | uniform_observation | 100 | 774 | 62 | 38 | 62 | 0 |
| simple_random | last_observation | 100 | 774 | 62 | 0 | 100 | 0 |
| stratified | uniform_observation | 100 | 730 | 0 | 100 | 0 | 0 |
| stratified | last_observation | 100 | 730 | 0 | 0 | 100 | 0 |
| disjoint_stratified | uniform_observation | 100 | 800 | 0 | 99 | 1 | 0 |
| disjoint_stratified | last_observation | 100 | 800 | 0 | 0 | 100 | 0 |

A comparação evita substituir silenciosamente participantes. A amostragem simples permite blocos homogêneos; a estratificada fixa a composição de desfechos; a disjunta não reutiliza registros.

## Teste de permutação dos desfechos

Os mesmos blocos e kernels foram mantidos; somente os rótulos binários foram permutados dentro de cada bloco, preservando a quantidade de rótulos positivos. A atribuição observada foi retirada da distribuição nula.

| Protocolo | Certificados observados | Certificados nulos | Mediana Δ observada | Mediana Δ nula | Mediana E_POM | Mediana Z_POM | Mediana p superior | Mediana p bilateral | Simetria exata |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| uniform_observation | 20 / 20 | 1380 / 1380 | 0.0770555 | 0.0627591 | 0.00502083 | 0.315152 | 0.385714 | 0.657143 | True |

E_POM subtrai de Δ inferior observado a média das atribuições nulas do mesmo bloco; Z_POM usa o desvio-padrão populacional nulo. A complementação global dos rótulos é resolvida por uma única representante canônica, preservando a simetria exata. Os p-valores são estatísticas de permutação calculadas separadamente em cada bloco e resumidas pela mediana; eles não corrigem dependência entre blocos nem substituem validação externa. A frequência nula é uma propriedade da geometria dos kernels e do desenho de permutação, não uma prevalência populacional.
