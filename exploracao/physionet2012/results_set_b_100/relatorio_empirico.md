# Validação empírica do POM — PhysioNet/CinC Challenge 2012 — set B

## Escopo

A análise usa registros reais do conjunto identificado no protocolo e o desfecho de mortalidade hospitalar. A entrada é a janela de 0–24 h; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 800; registros distintos: 651; registros reutilizados em mais de um bloco: 125; máximo de aparições de um registro: 4; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 100 | 99 | 1 | 0 | 0.050 | 0.0595037 |
| last_observation | 100 | 0 | 100 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Sensibilidade

| Cenário | Protocolo | Positivos | Sem excesso | Inconclusivos | Mediana de Δ inferior |
|---|---|---:|---:|---:|---:|
| base_24h | uniform_observation | 20 | 0 | 0 | 0.0580786 |
| base_24h | last_observation | 0 | 20 | 0 | 0 |
| base_6h | uniform_observation | 20 | 0 | 0 | 0.0450429 |
| base_6h | last_observation | 0 | 20 | 0 | 0 |
| vitals_24h | uniform_observation | 20 | 0 | 0 | 0.0548861 |
| vitals_24h | last_observation | 0 | 20 | 0 | 0 |
| renal_24h | uniform_observation | 20 | 0 | 0 | 0.0349329 |
| renal_24h | last_observation | 0 | 20 | 0 | 0 |

A sensibilidade usa sementes deslocadas por cenário e os mesmos critérios de certificação. Ela foi implementada para verificar estabilidade, não para substituir uma validação externa independente.

## Comparação de amostragem

| Esquema | Protocolo | Blocos | Registros distintos | Blocos homogêneos | Certificados | Sem excesso | Inconclusivos |
|---|---|---:|---:|---:|---:|---:|---:|
| simple_random | uniform_observation | 100 | 731 | 25 | 73 | 27 | 0 |
| simple_random | last_observation | 100 | 731 | 25 | 0 | 100 | 0 |
| stratified | uniform_observation | 100 | 651 | 0 | 99 | 1 | 0 |
| stratified | last_observation | 100 | 651 | 0 | 0 | 100 | 0 |
| disjoint_stratified | uniform_observation | 100 | 800 | 0 | 100 | 0 | 0 |
| disjoint_stratified | last_observation | 100 | 800 | 0 | 0 | 100 | 0 |

A comparação evita substituir silenciosamente participantes. A amostragem simples permite blocos homogêneos; a estratificada fixa a composição de desfechos; a disjunta não reutiliza registros.
