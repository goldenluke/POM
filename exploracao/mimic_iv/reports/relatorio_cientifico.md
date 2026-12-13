# Relatório científico — aplicação da EAL ao MIMIC-IV Demo

## Escopo e estado da evidência

A análise usa o MIMIC-IV Clinical Database Demo, subconjunto de 100 pacientes, baixado do PhysioNet e verificado pelos hashes distribuídos com o pacote. O estudo é uma prova de conceito computacional: não sustenta conclusões clínicas ou populacionais.

A unidade de seleção é a primeira estada elegível em UTI por paciente. charttime é tratado como tempo documentado de referência e storetime é preservado como metadado. O tempo real de aquisição e a disponibilidade legítima não são observados e permanecem desconhecidos.

## Coorte e protocolos temporais

Foram encontradas 100 pessoas, 275 internações e 140 registros de UTI. Após integridade temporal e exigência de pelo menos 6 horas, restaram 137 estadas candidatas; a regra de primeira estada selecionou 99 pacientes.

| Alvo | Regime | Treino | Validação | Teste | Total observado |
|---|---|---:|---:|---:|---:|
| G0 | retrospectivo 0–6 h | 48/0/11 | 12/0/8 | 12/0/8 | 72 |
| G1 | parcial 0–24 h | 50/9/0 | 16/4/0 | 20/0/0 | 86 |
| G4 | prospectivo 6–24 h | 45/9/5 | 15/4/1 | 19/0/1 | 79 |
| G5 | prospectivo 24–48 h | 32/26/1 | 12/8/0 | 8/12/0 | 52 |

Cada célula contém observados/censurados/ausentes ou insuficientes. G1 inclui a janela de entrada e é parcialmente retrospectivo. G4 e G5 não usam observações futuras nas entradas.

## Validação e qualidade dos eventos

A validação dos dicionários teve resultado **conforme** para 13 códigos; falhas: nenhuma.

Foram construídos históricos para 99 estadas. Eventos selecionados: labevents=17850, chartevents=30609, outputevents=7212, inputevents=16115.

A proveniência de cada evento guarda tabela, itemid, identificador de linha, relógio, unidade e qualidade. Três frequências cardíacas com valor zero violaram a faixa declarada e foram retidas como inválidas, sem serem usadas como medições fisiológicas válidas.

Na auditoria semântica, 30961 eventos foram registrados; 30961 não possuem tempo de aquisição observado. A condição de aquisição permanece inconclusiva.

## Recuperabilidade minimax e módulo de oscilação

E_L é calculado como 1/2 max((|g_i-g_j|-L d_ij)_+), em que L é constante de Lipschitz. omega(r) é calculado separadamente como o máximo da diferença de alvos entre pares com distância até r. O conjunto é finito e os números não são erros de generalização.

| Representação | Casos G1 | E(0,5) | E(1) | E(2) | E(4) | omega(0,5) | omega(1) | omega(2) | omega(4) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| R1 | 86 | 2.7975 | 2.295 | 1.29 | 0 | 0 | 1.6 | 3.8 | 6.6 |
| R2 | 86 | 1.93712 | 0.624243 | 0 | 0 | 0 | 0 | 0 | 0.2 |
| R3 | 86 | 0 | 0 | 0 | 0 | 0 | 0 | 0.1 | 0.5 |
| R4 | 86 | 1.83296 | 0.41591 | 0 | 0 | 0 | 0 | 0 | 0.2 |
| R5 | 86 | 2.9802 | 2.71039 | 2.17079 | 1.09158 | 0 | 0.2 | 6.5 | 6.6 |

As verificações monotônicas confirmaram E_L não crescente e omega não decrescente para R1–R5 em G0, G1, G4 e G5.

## Geometria

A geometria declarada usa L1 sobre coordenadas escaladas. Também foram calculadas L1/d, L2 e L2/sqrt(d), sem selecionar a métrica pelo resultado.

| Representação | Dimensão | mediana L1 | pares L1≤1 | E1 L1 | E1 L1/d | E1 L2 | E1 L2/sqrt(d) |
|---|---:|---:|---:|---:|---:|---:|---:|
| R1 | 10 | 19.016 | 4 | 2.295 | 5.8213 | 2.66319 | 4.57723 |
| R2 | 50 | 80.1713 | 0 | 0.624243 | 6.20416 | 2.41565 | 4.90984 |
| R3 | 60 | 111 | 0 | 0 | 6.89042 | 1.31979 | 6.1326 |
| R4 | 70 | 85.1724 | 0 | 0.41591 | 6.54587 | 2.40177 | 5.30175 |
| R5 | 5 | 28.4262 | 4 | 2.71039 | 3.14208 | 2.92749 | 3.10577 |

A mudança de dimensão normalizada e de norma altera os limites e o número de pares próximos. Portanto, E_L=0 em R3 na L1 escalada não pode ser lido sem a especificação geométrica.
Na L1 escalada, os pares testemunha de E_1 foram [32119961, 32391858] para R1 e [32119961, 39880770] para R2, R4 e R5; R3 não teve par testemunha em E_1.

## Comparadores convencionais

- R1: treino n=50; teste n=20; constante MAE=1.4914; Ridge MAE=0.80845; RMSE=1.52797; máximo=6.17278.
- R2: treino n=50; teste n=20; constante MAE=1.4914; Ridge MAE=0.669391; RMSE=1.40662; máximo=5.79906.
- R3: treino n=50; teste n=20; constante MAE=1.4914; Ridge MAE=1.26897; RMSE=2.14892; máximo=6.26892.
- R4: treino n=50; teste n=20; constante MAE=1.4914; Ridge MAE=0.737973; RMSE=1.44635; máximo=5.77766.
- R5: treino n=50; teste n=20; constante MAE=1.4914; Ridge MAE=1.05797; RMSE=2.16691; máximo=6.99737.

## POM exaustivo

O kernel principal contém 8 históricos e 341 estados; suas linhas somam exatamente 1. Foram avaliados 255 de 255 subconjuntos não vazios.
O risco global é [1/20, 1/20], com gap 0. O maior risco pareado é [1/20, 1/20], testemunhado por [30585761, 30665396].
O certificado POM retornou **conforme**. A comparação global–pareada foi classificada como **no_collective_excess_certified**, com ordem crítica [2, 2]. A mistura menos favorável global tem suporte em [30585761, 30665396].
A reprodução independente do cenário intermediário retornou **conforme**; o menor testemunho coletivo publicado tem 5 históricos ([34617352, 35009126, 35026312, 35128235, 35258379]) e excesso exato 59309/33520000.

## Sensibilidade estocástica

Foram executados 21 cenários pré-especificados; 1 apresentou limite inferior global estritamente acima da cota superior pareada.

| Cenário | Alvo | n | Estados | Subconjuntos | S inferior | S superior | O2 superior | Classificação |
|---|---|---:|---:|---:|---:|---:|---:|---|
| base | G1 | 8 | 341 | 37/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| sem_mascaramento | G1 | 8 | 341 | 37/255 | 0.00025 | 0.00025 | 0.00025 | no_collective_excess_certified |
| sem_ruido | G1 | 8 | 341 | 37/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| mascaramento_alto | G1 | 8 | 341 | 37/255 | 0.06 | 0.06 | 0.06 | no_collective_excess_certified |
| ruido_alto | G1 | 8 | 341 | 37/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| historicos_intermediarios | G1 | 8 | 371 | 255/255 | 0.0357694 | 0.0357694 | 0.034 | collective_excess_certified |
| historicos_finais | G1 | 8 | 267 | 37/255 | 0.483333 | 0.483333 | 0.483333 | no_collective_excess_certified |
| escala_alvo_dobrada | G1 | 8 | 341 | 37/255 | 0.025 | 0.025 | 0.025 | no_collective_excess_certified |
| quantizacao_fina | G1 | 8 | 357 | 37/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| quantizacao_grosseira | G1 | 8 | 283 | 37/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| historicos_quatro | G1 | 4 | 185 | 15/15 | 0.022 | 0.022 | 0.022 | no_collective_excess_certified |
| historicos_seis | G1 | 6 | 245 | 63/63 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| alvo_G0_retrospectivo | G0 | 8 | 432 | 255/255 | 0.024 | 0.024 | 0.024 | no_collective_excess_certified |
| alvo_G4_prospectivo | G4 | 8 | 341 | 255/255 | 0.05 | 0.05 | 0.05 | no_collective_excess_certified |
| alvo_G5_prospectivo | G5 | 8 | 300 | 255/255 | 2.7 | 2.7 | 2.7 | no_collective_excess_certified |
| dim_creatinina | G1 | 8 | 15 | 37/255 | 0.15 | 0.15 | 0.15 | no_collective_excess_certified |
| dim_creatinina_bun | G1 | 8 | 83 | 37/255 | 0.15 | 0.15 | 0.15 | no_collective_excess_certified |
| dominio_bun | G1 | 8 | 18 | 37/255 | 0.15 | 0.15 | 0.15 | no_collective_excess_certified |
| dominio_diurese | G1 | 8 | 6 | 37/255 | 0.55 | 0.55 | 0.55 | no_collective_excess_certified |
| escala_alvo_reduzida | G1 | 8 | 341 | 37/255 | 0.1 | 0.1 | 0.1 | no_collective_excess_certified |
| escala_heterogenea | G1 | 8 | 341 | 37/255 | 0.0545455 | 0.0545455 | 0.0545455 | no_collective_excess_certified |

## Estrutura de suporte e rede

No kernel principal, a dimensão de estados é 341, os suportes variam de 1 a 64 estados, a rede tem 28 arestas, 1 componente(s) e grau 7–7. O Jaccard médio dos suportes é 0.04692003810793472.
No cenário positivo, a dimensão é 371, o Jaccard médio é 0.07664804647014319 e a mistura menos favorável tem suporte de tamanho 5. Esses são descritores da instância, não condições necessárias ou suficientes.

## Falhas controladas

A matriz de falhas é sintética e testa mudanças de estado de contratos após mutações deliberadas. Ela não é uma taxa de sensibilidade clínica nem uma validação independente.

## Veredito crítico

O pipeline demonstra uma aplicação executável da EAL em históricos clínicos estruturados, com distinção entre E_L, omega, geometria, protocolo temporal, kernel e proveniência. A evidência não confirma superioridade clínica, generalização populacional, validade do tempo de aquisição ou eficácia contra falhas naturais. O resultado principal do POM é negativo quanto a excesso coletivo, mas a matriz de 21 cenários contém uma instância positiva; ambos devem ser preservados.

Reprodução: python3 mimic_iv/main.py --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2.
Custo observado da execução completa nesta máquina: 175.541 s; o custo combinatório publicado é de 255 subconjuntos no cenário principal e 255 no cenário positivo.
