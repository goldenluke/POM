# Validação empírica do POM — PhysioNet/CinC Challenge 2012

## Escopo

A análise usa registros reais do conjunto A e o desfecho de mortalidade hospitalar. A entrada é a janela de 0–24 h; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 160; registros distintos: 154; registros reutilizados em mais de um bloco: 6; máximo de aparições de um registro: 2; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 20 | 20 | 0 | 0 | 0.100 | 0.0514864 |
| last_observation | 20 | 0 | 20 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Teste de permutação dos desfechos

Os mesmos blocos e kernels foram mantidos; somente os rótulos binários foram permutados dentro de cada bloco, preservando a quantidade de óbitos. A atribuição observada foi retirada da distribuição nula.

| Protocolo | Certificados observados | Certificados nulos | Mediana Δ observada | Mediana Δ nula | Mediana p superior | Blocos observados acima da mediana nula |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 20 / 20 | 1372 / 1380 | 0.0514864 | 0.0543077 | 0.671429 | 7 / 20 |
| last_observation | 0 / 20 | 0 / 1380 | 0 | 0 | 1 | 0 / 20 |

O p-valor é uma estatística de permutação unilateral calculada separadamente em cada bloco e resumida pela mediana; ele não corrige dependência entre blocos nem substitui validação externa. A frequência nula é uma propriedade da geometria dos kernels e do desenho de permutação, não uma prevalência populacional.
