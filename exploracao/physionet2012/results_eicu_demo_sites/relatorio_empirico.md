# Validação empírica do POM — eICU Collaborative Research Database Demo 2.0.1

## Escopo

A análise usa registros reais do conjunto identificado no protocolo e o desfecho de mortalidade hospitalar. A entrada é a janela de 0–24 h; o kernel estocástico usa frequências de observações reais quantizadas. O controle usa apenas a última observação real. O estudo é por blocos e não é uma estimativa populacional ou uma validação clínica.

Esquema de amostragem: `stratified`; posições: 4; registros distintos: 4; registros reutilizados em mais de um bloco: 0; máximo de aparições de um registro: 1; blocos homogêneos: 0; substituições automáticas: 0.

## Resultados por protocolo

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração de risco global com gap zero | Mediana de Δ inferior |
|---|---:|---:|---:|---:|---:|---:|
| uniform_observation | 1 | 1 | 0 | 0 | 0.000 | 0.00303977 |
| last_observation | 1 | 0 | 1 | 0 | 1.000 | 0 |

A classificação positiva exige que o limite inferior do risco global seja maior que o limite superior de todos os pares. Quando o solucionador retorna intervalo não degenerado, os limites são preservados; isso não é tratado como igualdade exata. A diferença Δ inferior é o limite inferior do risco global menos o maior limite superior pareado.

## Interpretação

O protocolo de seleção uniforme produz um kernel não determinístico construído de observações reais e, nesta execução, apresentou excesso coletivo certificado na maioria dos blocos. O controle da última observação é determinístico e não apresentou excesso coletivo. O contraste é compatível com a hipótese de que a aleatoriedade da representação, e não apenas a presença de dados longitudinais, é necessária para o fenômeno coletivo.

Isso não demonstra que o processo clínico seja aleatório nem que o POM melhore decisões. A seleção uniforme é uma intervenção representacional auditável; a base fornece os valores observados, não a lei de aquisição. A confirmação deve incluir outras janelas, parâmetros, sementes, partições e uma avaliação aplicada pré-especificada.

## Replicação por centro

O protocolo foi executado separadamente em 29 de 186 centros com casos suficientes nas duas classes; 157 centros foram excluídos pelo critério pré-especificado de composição.

| Centro | Registros | Classe 0 | Classe 1 | Certificados estocásticos | Mediana Δ | Certificados determinísticos |
|---|---:|---:|---:|---:|---:|---:|
| 131 | 10 | 7 | 3 | 5 / 10 | 0.000142618 | 0 / 10 |
| 143 | 10 | 8 | 2 | 10 / 10 | 0.0301931 | 0 / 10 |
| 157 | 10 | 7 | 3 | 9 / 10 | 0.0169364 | 0 / 10 |
| 164 | 9 | 6 | 3 | 7 / 10 | 0.00869784 | 0 / 10 |
| 184 | 6 | 4 | 2 | 7 / 10 | 0.000646934 | 0 / 10 |
| 195 | 8 | 6 | 2 | 10 / 10 | 0.0157604 | 0 / 10 |
| 197 | 11 | 9 | 2 | 10 / 10 | 0.0411216 | 0 / 10 |
| 200 | 9 | 5 | 4 | 10 / 10 | 0.0295112 | 0 / 10 |
| 203 | 7 | 5 | 2 | 10 / 10 | 0.00611221 | 0 / 10 |
| 206 | 8 | 5 | 3 | 10 / 10 | 0.0224671 | 0 / 10 |
| 252 | 8 | 6 | 2 | 7 / 10 | 0.000430495 | 0 / 10 |
| 253 | 9 | 7 | 2 | 10 / 10 | 0.0402754 | 0 / 10 |
| 268 | 5 | 3 | 2 | 10 / 10 | 0.0246633 | 0 / 10 |
| 273 | 8 | 6 | 2 | 9 / 10 | 0.0291462 | 0 / 10 |
| 307 | 8 | 6 | 2 | 10 / 10 | 0.0159151 | 0 / 10 |
| 312 | 4 | 2 | 2 | 10 / 10 | 0.0239141 | 0 / 10 |
| 338 | 12 | 10 | 2 | 10 / 10 | 0.0177085 | 0 / 10 |
| 350 | 7 | 5 | 2 | 10 / 10 | 0.0432737 | 0 / 10 |
| 392 | 12 | 10 | 2 | 10 / 10 | 0.00982378 | 0 / 10 |
| 394 | 7 | 5 | 2 | 10 / 10 | 0.0131319 | 0 / 10 |
| 400 | 11 | 9 | 2 | 10 / 10 | 0.0430471 | 0 / 10 |
| 413 | 6 | 3 | 3 | 7 / 10 | 0.0254402 | 0 / 10 |
| 421 | 10 | 8 | 2 | 10 / 10 | 0.0493943 | 0 / 10 |
| 429 | 11 | 9 | 2 | 10 / 10 | 0.0243862 | 0 / 10 |
| 437 | 7 | 5 | 2 | 10 / 10 | 0.0371164 | 0 / 10 |
| 439 | 8 | 6 | 2 | 10 / 10 | 0.0375855 | 0 / 10 |
| 449 | 7 | 5 | 2 | 7 / 10 | 0.0265586 | 0 / 10 |
| 452 | 6 | 4 | 2 | 10 / 10 | 0.00196623 | 0 / 10 |
| 92 | 9 | 7 | 2 | 7 / 10 | 0.00391073 | 0 / 10 |

A análise por centro mede portabilidade do mesmo cálculo em subconjuntos locais; não constitui validação externa do eICU completo, e centros sem classes suficientes não são representados.
