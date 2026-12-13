# Recuperabilidade de representações de históricos renais: avaliação empírica delimitada no MIMIC-IV Demo

## Resumo proposto

Avalia-se uma especificação de auditoria de representações longitudinais em históricos clínicos estruturados do MIMIC-IV Clinical Database Demo. A análise seleciona a primeira estada elegível de terapia intensiva por paciente, constrói eventos tipados e separa uma janela de entrada de seis horas de quatro regimes temporais: conservação retrospectiva entre 0 e 6 horas, recuperação parcialmente retrospectiva entre 0 e 24 horas, recuperação prospectiva entre 6 e 24 horas e recuperação prospectiva entre 24 e 48 horas. Foram selecionadas 99 estadas de 100 pacientes; o alvo parcialmente retrospectivo G1 foi observado em 86 casos, o prospectivo G4 em 79 e o prospectivo G5 em 52.

O limite minimax é calculado por

$$
E_L(R,g)=\frac{1}{2}\max_{i,j}\left(|g_i-g_j|-L d(R_i,R_j)\right)_+,
$$

com $L$ como constante de Lipschitz. O módulo de oscilação $\omega(r)$ é calculado separadamente por raio de distância. R1–R5 foram comparadas em L1, L1 normalizada pela dimensão, L2 e L2 normalizada. R2 obteve MAE Ridge de 0,6694 no teste; R3 apresentou $E_L=0$ na L1 escalada, mas não preservou essa propriedade nas geometrias alternativas. Um kernel finito controlado foi avaliado em oito históricos e nos 255 subconjuntos não vazios. O risco global e o risco do par testemunha foram ambos exatamente $1/20$, com gap zero e ordem crítica 2. Em 21 cenários de sensibilidade, uma instância apresentou excesso coletivo certificado; seu menor testemunho tem cardinalidade 5. Os resultados demonstram viabilidade computacional, não validação clínica ou inferência populacional.

## Perguntas e hipóteses

H1 e H2 são avaliadas descritivamente pela comparação entre o limite minimax, o módulo de oscilação e métricas convencionais. H3 é avaliada pelo perfil exaustivo do POM, distinguindo igualdade de riscos de igualdade apenas de cotas superiores. H4 é investigada por métricas, escalas, dimensões, máscaras e quatro limiares. H5 é exercitada por falhas sintéticas conhecidas; sua avaliação independente permanece como trabalho futuro.

## Métodos

O estudo usa `subject_id`, `hadm_id` e `stay_id`, valida os `itemid` nos dicionários e mantém `charttime` e `storetime` sem convertê-los em tempo real de aquisição. R0 permanece uma sequência tipada; R1–R4 usam últimas observações, estatísticas, agregação horária e máscaras; R5 é PCA treinada somente no conjunto de treino e pode perder informação de máscara; R7 alimenta o kernel finito controlado.

A divisão contém 59 sujeitos no treino, 20 na validação e 20 no teste. Os tamanhos efetivos são preservados por alvo e por status de censura. G1 inclui as primeiras seis horas e é parcialmente retrospectivo; G4 começa após a janela de entrada; G5 cobre a janela 24–48 horas.

O POM usa probabilidades racionais de mascaramento `1/5`, ruído `1/10`, ruído de um bin para cada lado e quantização declarada. A instância principal enumera todos os 255 subconjuntos não vazios dos oito históricos. Cada subconjunto registra limites inferior e superior, gap, testemunha e mistura menos favorável.

## Resultados observados

| Representação | E(0,5) | E(1) | E(2) | MAE Ridge no teste |
|---|---:|---:|---:|---:|
| R1 | 2,7975 | 2,2950 | 1,2900 | 0,8084 |
| R2 | 1,9371 | 0,6242 | 0 | 0,6694 |
| R3 | 0 | 0 | 0 | 1,2690 |
| R4 | 1,8330 | 0,4159 | 0 | 0,7380 |
| R5 | 2,9802 | 2,7104 | 2,1708 | 1,0580 |

As curvas corrigidas verificaram computacionalmente que $E_L$ é não crescente e $\omega(r)$ é não decrescente. A mudança para L1/d, L2 ou L2/√d altera os limites; portanto, o zero de R3 não é uma propriedade independente da geometria.

O kernel principal teve 341 estados. O risco global foi $1/20$, o maior limite inferior e superior entre pares também foi $1/20$, e o par `[30585761, 30665396]` forneceu certificado inferior e superior correspondentes. A mistura menos favorável global concentrou massa $5/6$ e $1/6$ nesse par. O perfil exaustivo atingiu o risco global em cardinalidade 2.

No cenário positivo, o kernel publicado possui 371 estados e 255 subconjuntos avaliados. O maior limite superior pareado é $17/500$, enquanto o limite inferior global é $1198989/33520000$, com excesso exato $59309/33520000$. O menor testemunho é `[34617352, 35009126, 35026312, 35128235, 35258379]`. Um verificador independente confirmou as massas, os certificados primal/dual e a separação; o limite superior global mantém gap residual de aproximadamente $7,16\times10^{-18}$.

## Discussão e limitações

Os resultados favoráveis são de engenharia e verificabilidade: os códigos foram validados, os protocolos temporais foram separados, os hashes e parâmetros foram registrados, as monotonicidades foram testadas e o POM principal foi enumerado integralmente. A divergência entre R3 em $E_L$ e seu MAE Ridge mostra que recuperabilidade geométrica e desempenho preditivo não produzem necessariamente a mesma ordenação.

O conjunto contém somente 100 pacientes e não permite estimativa clínica ou populacional. As escalas da geometria não foram calibradas externamente. R1–R3 codificam ausência como zero sem máscara explícita; R4 torna a ausência observável e R5 pode comprimi-la. O tempo de aquisição e a disponibilidade legítima permanecem desconhecidos. O POM usa kernels controlados, não mecanismos de ruído estimados da prática clínica. As falhas utilizadas no desenvolvimento são sintéticas e conhecidas.

## Conclusão proposta

No MIMIC-IV Demo, a especificação fornece uma linguagem executável para separar contratos semânticos, limites minimax, módulo de oscilação, geometrias, kernels controlados e proveniência. A instância principal não apresentou excesso coletivo além de um par, mas uma das 21 configurações encontrou excesso certificado com testemunho mínimo de cinco históricos. A evidência sustenta viabilidade e reprodutibilidade em pequena escala, não superioridade clínica, generalização populacional ou validade da aquisição original.
