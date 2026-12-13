# Validação empírica do POM — eICU Collaborative Research Database Demo 2.0.1

## Escopo

A análise usa registros reais do conjunto identificado no protocolo e o alvo binário `hospitaldischargestatus == Expired`. A entrada é a janela declarada no protocolo; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 160; registros distintos: 139; registros reutilizados em mais de um bloco: 16; máximo de aparições de um registro: 3; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 20 | 20 | 0 | 0 | 0.000 | 0.0580384 |
| last_observation | 20 | 0 | 20 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Teste de permutação dos desfechos

Os mesmos blocos e kernels foram mantidos; somente os rótulos binários foram permutados dentro de cada bloco, preservando a quantidade de rótulos positivos. A atribuição observada foi retirada da distribuição nula.

| Protocolo | Certificados observados | Certificados nulos | Mediana Δ observada | Mediana Δ nula | Mediana E_POM | Mediana Z_POM | Mediana p superior | Mediana p bilateral | Simetria exata |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| uniform_observation | 20 / 20 | 1372 / 1380 | 0.0580384 | 0.0480689 | 0.00789323 | 0.351033 | 0.4 | 0.457143 | True |

E_POM subtrai de Δ inferior observado a média das atribuições nulas do mesmo bloco; Z_POM usa o desvio-padrão populacional nulo. A complementação global dos rótulos é resolvida por uma única representante canônica, preservando a simetria exata. Os p-valores são estatísticas de permutação calculadas separadamente em cada bloco e resumidas pela mediana; eles não corrigem dependência entre blocos nem substituem validação externa. A frequência nula é uma propriedade da geometria dos kernels e do desenho de permutação, não uma prevalência populacional.
