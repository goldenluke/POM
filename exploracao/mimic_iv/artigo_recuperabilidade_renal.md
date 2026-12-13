---
title: 'Obstruções coletivas certificadas na recuperabilidade de representações longitudinais: uma aplicação ao MIMIC-IV'
status: 'manuscrito científico — estudo empírico finito'
lang: pt-BR
tags: [EAL, POM, MIMIC-IV, históricos clínicos, recuperabilidade, auditoria]
---

# Obstruções coletivas certificadas na recuperabilidade de representações longitudinais: uma aplicação ao MIMIC-IV

**Uma avaliação finita de semântica temporal, limites minimax e falhas controladas**

## Resumo

Representações de históricos clínicos podem conservar algumas respostas e destruir outras, mesmo quando produzem vetores numericamente estáveis. Este artigo instancia a Especificação para Auditoria Longitudinal (EAL) [10] em históricos estruturados do MIMIC-IV Clinical Database Demo e avalia a recuperabilidade de alvos renais sob uma métrica minimax finita. A análise seleciona a primeira estada elegível de terapia intensiva por paciente, constrói eventos tipados a partir de exames laboratoriais, sinais vitais, diurese e entradas, e separa uma janela de entrada de seis horas do alvo primário, o máximo de creatinina nas primeiras 24 horas. Foram selecionadas 99 estadas de 100 pacientes; 86 apresentaram o alvo primário observado. Cinco representações numéricas foram comparadas por um limite finito $E_L$ e por regressão Ridge em uma divisão por paciente. R2 obteve o menor erro médio absoluto de Ridge no teste, enquanto R3 apresentou $E_L=0$ nos limiares avaliados; esses resultados não estabelecem superioridade nem generalização. Um Perfil de Obstruções Minimax (POM) foi calculado em um kernel finito controlado, com probabilidades racionais de mascaramento e ruído, para oito históricos. O risco global certificado foi $1/20$, igual à maior cota superior entre pares, com gap exato igual a zero. Em uma matriz de 21 cenários, também foi certificada uma obstrução coletiva: a primeira obstrução estrita em relação à cota pareada surgiu em $k=3$, e a ordem crítica global foi $\kappa_{\mathrm{obs}}=5$, com valor exato $\mathcal S=1198989/33520000\approx0,0357694$, gap primal–dual zero e cota pareada $17/500=0,034$. Como controle analítico separado, o artigo caracteriza exatamente o perfil de estrelas heterogêneas e suas constantes extremais; essa classe não é imposta ao kernel MIMIC-IV. A auditoria encontrou três eventos fora da faixa declarada, preservados como inválidos, e não pôde determinar o tempo real de aquisição de 30.961 eventos. O estudo demonstra a execução reprodutível de contratos semânticos, limites geométricos e certificados finitos, mas não constitui validação clínica, inferência populacional ou estimativa de ruído hospitalar.

**Palavras-chave:** históricos clínicos; representação longitudinal; recuperabilidade minimax; proveniência; MIMIC-IV; auditoria; decisão finita.

## Abstract

Clinical-history representations may preserve some answers while destroying others, even when they produce numerically stable vectors. This article instantiates the Longitudinal Audit Specification (EAL) [10] on structured MIMIC-IV Clinical Database Demo histories and evaluates renal-target recoverability under a finite minimax metric. The analysis selects the first eligible intensive-care stay per patient, builds typed events from laboratory tests, vital signs, urine output and inputs, and separates a six-hour input window from the primary target, maximum creatinine during the first 24 hours. Ninety-nine stays from 100 patients were selected; 86 had an observed primary target. Five numerical representations were compared by a finite bound $E_L$ and by Ridge regression in a patient-level split. R2 achieved the lowest test mean absolute error, whereas R3 had $E_L=0$ at the evaluated thresholds; these findings do not establish superiority or generalization. A Minimax Obstruction Profile (POM) was computed on a controlled finite kernel with rational masking and noise probabilities for eight histories. The certified global risk was $1/20$, equal to the largest pairwise upper bound, with an exact zero gap. A matrix of 21 scenarios also contained a certified collective obstruction: the first strict obstruction relative to the pairwise bound occurred at $k=3$, while the global critical order was $\kappa_{\mathrm{obs}}=5$, with exact value $\mathcal S=1198989/33520000\approx0.0357694$, zero primal–dual gap and pairwise bound $17/500=0.034$. As a separate analytic control, the article gives the exact heterogeneous-star profile and its extremal constants; the MIMIC-IV kernel is not assumed to belong to that class. The audit found three out-of-range events, retained as invalid, and could not determine the actual acquisition time of 30,961 events. The study demonstrates reproducible execution of semantic contracts, geometric bounds and finite certificates, but it is not a clinical validation, population inference or estimate of hospital noise.

**Keywords:** clinical histories; longitudinal representation; minimax recoverability; provenance; MIMIC-IV; auditing; finite decision theory.

## 1. Introdução

Um histórico clínico estruturado não é apenas uma coleção de números. Cada registro possui identidade, unidade, domínio semântico, tempo de referência, qualidade e relação com uma estada, uma internação e um paciente. A conversão desse histórico em um vetor fixo pode facilitar a comparação e a predição, mas também pode ocultar ausência, colapsar medições distintas ou incluir informação cuja disponibilidade temporal não foi demonstrada.

O problema estudado aqui é mais restrito que a reconstrução do prontuário ou a previsão clínica. Dado um histórico $H$, uma representação $R(H)$ e um alvo escalar $g(H)$, pergunta-se quanto a representação permite recuperar do alvo quando duas representações são próximas. O objetivo é medir a obstrução induzida pela representação e verificar se contratos básicos de identidade, temporalidade, qualidade e proveniência permanecem auditáveis.

O estudo tem quatro contribuições delimitadas:

1. uma construção reprodutível de históricos tipados de terapia intensiva, com validação dos códigos utilizados e separação explícita entre tempo documentado e tempo de aquisição;
2. uma comparação finita entre representações de últimas observações, estatísticas, agregação horária, máscaras e PCA, usando o máximo de creatinina em 24 horas como alvo primário;
3. um cálculo exato, em subproblema pequeno, do POM sob um kernel controlado de quantização, mascaramento e ruído;
4. uma matriz de falhas deliberadamente injetadas para testar contratos estruturais de proveniência, associação, ordem temporal, faixa e qualidade.
5. uma caracterização exata de estrelas heterogêneas como controle analítico para distinguir perfis fechados de conclusões específicas do kernel MIMIC-IV.

O artigo não reivindica uma teoria clínica nova, um estimador populacional ou uma demonstração de superioridade sobre métodos preditivos. A contribuição é uma aplicação metodológica específica, com resultados finitos, hipóteses visíveis e limitações verificáveis.

## 2. Perguntas e escopo da evidência

As perguntas foram formuladas antes da leitura dos resultados numéricos:

- **Q1 — recuperabilidade:** como variam os limites $E_L$ entre as representações quando o alvo é o máximo de creatinina nas primeiras 24 horas?
- **Q2 — comparação convencional:** a ordenação por $E_L$ coincide com a ordenação por erro de um preditor Ridge em um teste separado por paciente?
- **Q3 — obstrução coletiva:** o risco global do POM excede a maior cota obtida em subproblemas de dois históricos?
- **Q4 — escala:** os valores de $E_L$ permanecem estáveis quando a constante de Lipschitz, a métrica, a dimensão normalizada e as escalas variam?
- **Q5 — auditoria:** os contratos detectam mutações estruturais introduzidas artificialmente nos históricos e nos artefatos?

Q1 e Q2 são descritivas e não formam um teste de hipótese clínica. Q3 é um resultado negativo ou positivo apenas para o kernel finito declarado. Q4 é uma análise de sensibilidade a quatro limiares, não uma calibração universal de escala. Q5 mede a capacidade dos contratos na matriz sintética de falhas, não a sensibilidade a falhas naturais de um hospital.

## 3. Dados, coorte e unidade de análise

### 3.1. Fonte e seleção

Foram usados os arquivos estruturados do [MIMIC-IV Clinical Database Demo](https://www.physionet.org/content/mimic-iv-demo/2.2/), disponibilizados pelo PhysioNet. A unidade de análise é a primeira estada elegível de UTI por `subject_id`, vinculada a uma internação por `hadm_id` e a uma estada por `stay_id`. A estada precisava possuir ligação estrutural válida e duração mínima de seis horas, suficiente para a janela de entrada, mas não suficiente para garantir a observação dos alvos futuros.

| Etapa | Contagem |
|---|---:|
| Pessoas em `patients` | 100 |
| Internações em `admissions` | 275 |
| Registros em `icustays` | 140 |
| Estadas candidatas após integridade e duração | 137 |
| Primeira estada elegível por paciente | 99 |
| Casos com G1 observado | 86 |

Os códigos foram validados nos dicionários antes da extração. Os exames laboratoriais incluíram creatinina `50912`, ureia nitrogenada `51006`, sódio `50983`, potássio `50971`, cloreto `50902` e bicarbonato `50882`. Os sinais vitais incluíram frequência cardíaca `220045`, pressão sistólica não invasiva `220179` e pressão diastólica não invasiva `220180`. A diurese foi extraída dos itens `226559`, `226560`, `226566` e `227489`.

### 3.2. Janelas temporais e alvos

O primeiro intervalo de seis horas é a janela de entrada. A análise separa quatro regimes temporais:
 
- $G_0$: conservação retrospectiva do máximo de creatinina observado entre 0 e 6 horas;
- $G_1$: recuperação parcialmente retrospectiva do máximo entre 0 e 24 horas, pois inclui a janela de entrada;
- $G_4$: recuperação prospectiva do máximo entre 6 e 24 horas;
- $G_5$: recuperação prospectiva do máximo entre 24 e 48 horas.
 
O alvo parcialmente retrospectivo é
 
$$
G_1(H)=\max\{c_e:\ e\in H,\ 0\le \tau_e-\operatorname{intime}<24\ \mathrm{h}\},
$$
 
onde $c_e$ é uma medida de creatinina válida. Os alvos adicionais são:
 
$$
G_0(H)=\max\{c_e:\ e\in H,\ 0\le \tau_e-\operatorname{intime}<6\ \mathrm{h}\},
$$
 
$$
G_2(H)=c_{\mathrm{último}}-c_{\mathrm{primeiro}},\qquad
G_3(H)=\sum_{e\in H_{0:24}}\operatorname{urina}(e),\qquad
G_4(H)=\max\{c_e:\ 6\le \tau_e-\operatorname{intime}<24\ \mathrm{h}\},\qquad
G_5(H)=\max\{c_e:\ 24\le \tau_e-\operatorname{intime}<48\ \mathrm{h}\}.
$$
 
$G_2$ exige pelo menos duas medidas válidas de creatinina. $G_3$ é a soma da diurese registrada na janela. $G_4$ e $G_5$ são prospectivos em relação à entrada de seis horas e são marcados como censurados quando a estada termina antes da janela correspondente; não são transformados silenciosamente em zero.

`charttime` é tratado como tempo documentado de referência. `storetime` é preservado como metadado, mas nenhum dos dois é interpretado como prova do instante real de aquisição ou da disponibilidade legítima da informação. Essa distinção é essencial para a auditoria temporal.

## 4. Históricos tipados e contratos da EAL

Um evento é modelado por

$$
e=(i,u,v,\tau,c,a,m,q,p,\sigma),
$$
 
em que $i$ é o domínio, $u$ a identidade, $v$ a revisão, $\tau$ o tempo de referência, $c$ e $a$ os campos temporais adicionais disponíveis, $m$ a medida, $q$ a qualidade, $p$ o contexto e $\sigma$ o estado semântico. Na extração realizada, o tempo de aquisição não estava disponível; essa ausência foi preservada e não imputada.

Cada evento também conserva a tabela de origem, o `itemid`, o identificador de linha, a unidade, o relógio de referência e o vínculo com a estada. A filtragem usa apenas as observações dentro da estada selecionada e na janela declarada. Valores não numéricos, flags inválidas e medidas fora da faixa declarada não são convertidos em observações válidas.

Os contratos auditados foram:

| Contrato | Resultado |
|---|---|
| Identidade e ligação paciente–internação–UTI | conforme |
| Proveniência dos eventos | conforme |
| Ordem temporal documentada | conforme |
| Faixas declaradas | violado localmente por 3 eventos |
| Tempo de aquisição | inconclusivo |
| Transporte entre esquemas | inconclusivo, sem contrato pré-especificado |

Os três eventos fora da faixa declarada eram frequências cardíacas com valor zero. Foram retidos no histórico com estado inválido para tornar a falha observável, mas não participaram como medições fisiológicas válidas. Ao todo, foram selecionados 17.850 eventos laboratoriais, 30.609 eventos de sinais vitais, 7.212 eventos de saída e 16.115 eventos de entrada; após a filtragem de validade e estada, o conjunto auditado continha 30.961 eventos históricos.

## 5. Representações avaliadas

Todas as representações numéricas usam a janela de entrada de seis horas e escalas declaradas antes do cálculo dos resultados. As variáveis são creatinina, ureia nitrogenada, sódio, potássio, cloreto, bicarbonato, frequência cardíaca, pressão sistólica, pressão diastólica e diurese.

| Representação | Construção | Tratamento de ausência |
|---|---|---|
| R0 | sequência tipada de eventos; digest apenas como identificador auxiliar | estado e proveniência preservados |
| R1 | última observação válida de cada variável | zero numérico sem máscara explícita |
| R2 | média, mínimo, máximo, mediana e desvio-padrão por variável | zero numérico sem máscara explícita |
| R3 | médias por hora em seis compartimentos | zero numérico sem máscara explícita |
| R4 | estatísticas de R2, máscara e extensão temporal | máscara explícita |
| R5 | PCA ajustada somente no conjunto de treino sobre R4 | recebe coordenadas de ausência de R4, mas a projeção pode ser lossy |
| R7 | estado quantizado de creatinina, ureia e diurese | máscara explícita; usado no kernel controlado |

As escalas numéricas de R1–R5 foram fixadas antes da análise. As unidades são as unidades documentadas na fonte:

| Variável | Unidade | Escala usada na distância |
|---|---|---:|
| creatinina | mg/dL | 1 |
| ureia nitrogenada | mg/dL | 10 |
| sódio | mEq/L | 10 |
| potássio | mEq/L | 1 |
| cloreto | mEq/L | 10 |
| bicarbonato | mEq/L | 10 |
| frequência cardíaca | bpm | 20 |
| pressão sistólica | mmHg | 20 |
| pressão diastólica | mmHg | 10 |
| diurese | mL | 500 |

Para R7, a quantização é `round(creatinina / 0.1)`, `round(ureia / 1)` e `round(diurese / 100)`, isto é, em bins de 0,1 mg/dL, 1 mg/dL e 100 mL, respectivamente. O arredondamento ao inteiro é o implementado por Python; ausência de observação gera `None`. Nos oito históricos do cenário coletivo, as linhas quantizadas foram publicadas integralmente na seção 7.7.

R6 não foi executada: a representação exigiria uma justificativa adicional de custo e de tamanho amostral. A codificação numérica de ausência em R1–R3 é uma escolha de representação, não uma afirmação de que zero seja uma medida fisiológica. Por isso, resultados de R1–R3 devem ser interpretados junto com R4, que torna a ausência observável; R5 recebe essa informação no ajuste, mas a projeção PCA pode ser lossy e não garante que a ausência permaneça recuperável.

## 6. Métricas e procedimentos

### 6.1. Limite finito de recuperabilidade

Seja $d_\lambda$ a distância L1 entre vetores, com cada coordenada dividida pela escala positiva declarada para sua variável. Para os casos com alvo $G_1$ observado, o limite minimax é
 
$$
E_L(R,G_1)=\frac{1}{2}\max_{i,j}
\left(|G_1(H_i)-G_1(H_j)|-L\,d_\lambda(R(H_i),R(H_j))\right)_+.
$$
 
Aqui $L$ é uma constante de Lipschitz e $(x)_+=\max(x,0)$. O fator $1/2$ faz parte da definição minimax. A forma do limite é compatível com os envelopes de extensão Lipschitz em valores reais [5], mas o cálculo deste artigo é apenas finito e explícito. O máximo inclui apenas o conjunto finito analisado; portanto, $E_L$ é uma avaliação amostral do erro ótimo sob a penalização geométrica e não um erro de generalização.
 
Separadamente, o módulo de oscilação empírico é
 
$$
\omega_R(r;G_1)=\max_{\substack{i<j\\d_\lambda(R(H_i),R(H_j))\le r}}
|G_1(H_i)-G_1(H_j)|.
$$
 
Nesse segundo objeto, $r$ é um raio de distância. Por construção, $E_L$ é não crescente em $L$, enquanto $\omega_R(r;G_1)$ é não decrescente em $r$. O cálculo usa $L,r\in\{0{,}5,1,2,4\}$ e verifica ambas as monotonicidades.

O máximo de $\omega_R$ é tomado sobre pares distintos $i<j$; quando esse conjunto é vazio, adota-se a convenção $\omega_R(r)=0$ e nenhum par testemunha é emitido. Para $E_L$, os pares autoidentificados contribuem zero. Os valores de $E_L$ e $\omega$ apresentados para as representações são avaliações em ponto flutuante; o POM, em contraste, preserva frações exatas para o kernel e para os certificados publicados.

### 6.2. Comparador preditivo

Foi usada uma divisão determinística por paciente, com semente declarada `20261209`, 59 sujeitos no treino, 20 na validação e 20 no teste. A PCA de R5 foi ajustada exclusivamente no treino. Para cada representação R1–R5, compararam-se um preditor constante, baseado na média do treino, e uma regressão Ridge com $\alpha=1$ [3], implementada no ecossistema descrito em [4]. Foram calculados MAE, RMSE e maior erro absoluto no teste. Os tamanhos efetivos variam por alvo porque a observação e a censura são preservadas. A comparação é descritiva e não envolve ajuste de hiperparâmetros por desempenho clínico.

### 6.3. Perfil de Obstruções Minimax

R7 fornece uma base finita quantizada para creatinina, ureia e diurese. Para uma linha-base $x_i=(x_{i1},x_{i2},x_{i3})$, o kernel usado é o produto independente $K_i=K_{i1}\otimes K_{i2}\otimes K_{i3}$. Em cada coordenada observada, $K_{i\ell}$ atribui massa $1/5$ a `None`, $7/10$ ao bin original e $1/20$ a cada um dos bins $x_{i\ell}-1$ e $x_{i\ell}+1$. Assim, a massa total de ruído é $1/10$ e as transformações são independentes entre coordenadas. Uma coordenada-base ausente permanece `None` com probabilidade um. Não há truncamento nem renormalização nas fronteiras: bins inteiros abaixo de zero e acima do máximo observado permanecem estados válidos do alfabeto. As probabilidades são racionais e cada linha do kernel soma exatamente um.

Para um kernel finito $K$, alvos $g_i$ e recuperador $A$, o risco é avaliado pela perda absoluta normalizada. O POM calcula as melhores cotas minimax no subproblema declarado e registra o perfil obtido ao restringir o conjunto de históricos. A análise global usou oito históricos e enumerou os $2^8-1=255$ subconjuntos não vazios do mesmo problema. O certificado verifica a massa exata das linhas, os limites global e pareado e a igualdade entre os limites inferior e superior quando o certificado é exato. O cenário publicado seleciona os oito casos com $G_1$ observado no bloco intermediário da lista de casos elegíveis ordenada por `stay_id`; casos censurados, ausentes ou insuficientes não são convertidos em zero nem entram no kernel.

Além da instância principal, foram definidos previamente 21 cenários de sensibilidade, variando número de históricos, mascaramento, ruído, quantização, escala homogênea e heterogênea, alvo temporal e domínio dimensional dos biomarcadores. Os cenários não foram escolhidos após observar o sinal de obstrução.

#### Interface EAL--POM nesta aplicação

Nesta aplicação, a EAL e o POM têm papéis distintos. A EAL fixa os históricos elegíveis, a janela temporal, o alvo, as unidades, a regra de ausência, a quantização e as condições de evidência. O POM recebe, depois disso, a instância finita $(J,V,K,g,s,\mathcal A)$. Para cada histórico, a linha $K_i$ é a lei declarada da saída quantizada sob o protocolo de mascaramento e ruído; quando a transformação é determinística, ela é uma massa de Dirac. A redução é matematicamente válida porque as linhas são não negativas e somam um, os alvos e escalas estão ligados aos mesmos históricos, o decodificador usa apenas a saída do kernel e a perda calculada é a perda absoluta normalizada declarada.

O que é preservado é o risco minimax e o perfil da instância finita especificada. O que não é preservado automaticamente é a semântica clínica do alvo, a disponibilidade real da informação, a representatividade populacional ou a existência de um processo hospitalar que tenha exatamente a lei $K$. As probabilidades do kernel são um modelo controlado de análise, não uma estimativa do ruído hospitalar. Assim, a equivalência EAL--POM é uma especificação de redução auditável, não um resultado que transforme todo histórico longitudinal em estrela.

O controle analítico de estrelas usado a seguir exige ainda uma linha central ponderada e folhas determinísticas em estados distintos, com perda escalar absoluta e ações desacopladas. O kernel MIMIC-IV deste estudo não é declarado como estrela; seus valores globais e perfis são obtidos pelo LP e pela enumeração do POM geral. A fórmula de estrela serve apenas como classe de controle matemático, e não como aproximação silenciosa da instância clínica.

#### Controle analítico: perfil exato de estrelas heterogêneas

Considere uma família finita escalar com um estado central e $m$ folhas. A linha do centro atribui massas $w_j>0$, com $\sum_jw_j=1$, aos estados de saída das folhas; a folha $j$ é determinística no estado $j$. Se o alvo central é $c_0$, o alvo da folha $j$ é $c_j$ e as escalas são $s_0,s_j>0$, escreva $b_j=c_j-c_0$ e, para um conjunto de folhas $T$,

$$
R(T)=\frac{\sum_{j\in T}w_j|b_j|}{s_0+\sum_{j\in T}w_js_j},
\qquad R(\varnothing)=0.
$$

Na forma normal, ponha

$$
q_0=s_0,\qquad q_j=w_js_j,\qquad \rho_j=\frac{|b_j|}{s_j}.
$$

Então

$$
R(T)=\frac{\sum_{j\in T}q_j\rho_j}{q_0+\sum_{j\in T}q_j},
$$

e, para $j\notin T$,

$$
R(T\cup\{j\})-R(T)=
\frac{q_j\bigl(\rho_j-R(T)\bigr)}
{q_0+\sum_{i\in T}q_i+q_j}.
$$

Portanto, a inclusão de uma folha depende do contraste relativo $\rho_j$ e da massa efetiva $q_j$; com massas heterogêneas, não é válido ordenar as folhas apenas pelos contrastes.

O perfil exato da estrela é

$$
\mathfrak O_k=\max_{|T|\le k-1}R(T),
\qquad \mathcal S=\max_T R(T).
$$

Se $\mathcal S>0$, a menor testemunha global contém o centro e exatamente as folhas

$$
A_{\mathcal S}=\{j:|b_j|>\mathcal S s_j\},
$$

de modo que

$$
\kappa_{\mathrm{obs}}=1+|A_{\mathcal S}|.
$$

A classificação de maximizadores da razão é

$$
A_{\mathcal S}\subseteq T\subseteq A_{\mathcal S}\cup Z_{\mathcal S},
\qquad
Z_{\mathcal S}=\{j:|b_j|=\mathcal S s_j\}.
$$

Ela não deve ser confundida com a classificação de famílias testemunhas. Para uma família de folhas $J$, vale

$$
\mathcal S_J=\max_{T\subseteq J}R(T)=\mathcal S
\quad\Longleftrightarrow\quad
A_{\mathcal S}\subseteq J.
$$

Logo, o conjunto mínimo é único; os maximizadores de $R$ são $2^{|Z_{\mathcal S}|}$, enquanto as famílias globais de folhas são $2^{m-|A_{\mathcal S}|}$. Folhas inativas podem integrar uma família global desde que todas as folhas ativas estejam presentes. A prova reduz a viabilidade em erro $e$ à desigualdade

$$
\sum_{j\in J}w_j(|b_j|-es_j)_+\le es_0,
$$

pois a ação mais próxima de zero é ótima em cada folha. Para uma ordem limitada $l=k-1$, a forma ativa é

$$
\Phi_l(e)=\max_{|T|\le l}\sum_{j\in T}w_j(|b_j|-es_j),
\qquad
\mathfrak O_{l+1}=\inf\{e\ge0:\Phi_l(e)\le es_0\}.
$$

Como $\Phi_l$ é a soma das até $l$ maiores parcelas positivas, seus únicos pontos de quebra são cruzamentos entre parcelas e os zeros $|b_j|/s_j$. Isso fornece um algoritmo exato por aritmética racional, sem enumeração exponencial de subconjuntos, quando se varrem as ordenações entre pontos de quebra.

Definindo $F_l(e)=\Phi_l(e)-s_0e$, obtém-se uma função contínua, convexa, linear por partes e estritamente decrescente. Portanto cada nível satisfaz a caracterização residual única

$$
F_l(\mathfrak O_{l+1})=0.
$$

No nível global, a função

$$
F(e)=\sum_{j=1}^m w_j(|b_j|-es_j)_+-es_0
$$

tem uma única raiz não negativa, e $F(e)=0$ equivale a $e=\mathcal S$. Assim, um candidato racional pode ser certificado sem enumerar subconjuntos. A ação global correspondente é única e, em coordenadas centradas no alvo do centro, é

$$
a_j^*=\operatorname{sgn}(b_j)(|b_j|-\mathcal S s_j)_+.
$$

Para certificar uma família específica, ações fora do conjunto de folhas selecionado devem ser explicitamente fixadas em zero. Um valor $R(T)$ fornece uma cota inferior para a família que contém $T$; ele fornece igualdade somente quando $T$ maximiza $R(U)$ entre os subconjuntos admissíveis dessa família.

Para o risco global, a ordenação por contraste relativo é suficiente. Se $\rho_{(1)}\ge\cdots\ge\rho_{(m)}$ e

$$
r_t=\frac{\sum_{j=1}^tq_{(j)}\rho_{(j)}}{q_0+\sum_{j=1}^tq_{(j)}},
\qquad r_0=0,
$$

então $\mathcal S=\max_{0\le t\le m}r_t$, em $O(m\log(m+1))$ operações aritméticas. Essa simplificação vale para o risco global, não para todo o perfil limitado por cardinalidade.

Os cruzamentos entre funções com o mesmo declive são tratados como funções paralelas distintas ou idênticas, sem inserir ponto isolado; cortes repetidos são eliminados e empates recebem desempate determinístico. O algoritmo calcula o valor do perfil e uma testemunha por nível, mas não enumera todas as testemunhas empatadas.

No caso unitário, com $s_0=s_j=1$, o supremo da razão entre risco global e perfil de ordem $k$ é, para $l=k-1$,

$$
C^{\star,\mathrm{unit}}_{m,k}=\max\left\{\frac{m+l}{2l},\frac{m-1}{l}\right\}.
$$

O primeiro ramo é atingido pela estrela uniforme quando $l\ge m-2$. Quando $l<m-2$, o segundo ramo é um supremo estrito para pesos positivos, aproximado por $m-1$ folhas ativas de peso pequeno e uma folha de alvo zero. Por exemplo, para $m=4$, $k=2$, $w=(1,1,1,17)/20$ e $b=(1,1,1,0)$,

$$
\mathcal S=\frac{3}{23},\qquad \mathfrak O_2=\frac{1}{21},\qquad
\frac{\mathcal S}{\mathfrak O_2}=\frac{63}{23}>\frac52.
$$

Esse controle é matematicamente fechado, mas não é uma modelagem adicional do kernel clínico. As linhas R7 do experimento MIMIC-IV têm interseção de suporte entre todos os pares, mas não formam automaticamente uma estrela; a análise publicada usa o kernel completo, enumeração de subconjuntos e certificados primal–duais. Nenhuma conclusão do perfil de estrelas é transferida ao MIMIC sem verificar as hipóteses de estrela.

O exemplo também separa razão maximizadora e família testemunha: a razão da família completa pode ser menor que $\mathcal S$, enquanto o risco da família completa continua sendo $\mathcal S$ porque ela contém uma subfamília maximizadora.

### 6.4. Falhas controladas

Foram introduzidas mutações independentes e simultâneas: conversão de unidade, ausência convertida em zero, vazamento futuro, duplicação, reordenação, associação incorreta, ruído inválido, colisão de compressão, alteração de marcador de artefato, omissão de proveniência e ausência de estado semântico. O objetivo é verificar transições de contrato, não estimar desempenho em falhas reais.

## 7. Resultados

### 7.1. Recuperabilidade

Os valores de $E_L$ para G1 foram:

| Representação | Casos | $E_{0,5}$ | $E_1$ | $E_2$ | $E_4$ |
|---|---:|---:|---:|---:|---:|
| R1 | 86 | 2,7975 | 2,2950 | 1,2900 | 0 |
| R2 | 86 | 1,9371 | 0,6242 | 0 | 0 |
| R3 | 86 | 0 | 0 | 0 | 0 |
| R4 | 86 | 1,8330 | 0,4159 | 0 | 0 |
| R5 | 86 | 2,9802 | 2,7104 | 2,1708 | 1,0916 |

R3 apresentou limite zero nos quatro valores de $L$ avaliados. Esse resultado não significa que R3 reconstrua o histórico, nem que tenha melhor desempenho preditivo. Ele significa apenas que, na penalização L1 escalada e nos pares finitos encontrados, o máximo de $\left(|\Delta G_1|-L d\right)_+$ foi zero. R5 apresentou os maiores limites nos quatro valores positivos de $L$, enquanto R2 e R4 caíram para zero a partir de $L=2$.

Para os alvos prospectivos, o perfil completo de $E_L$ foi:

| Alvo | Representação | Casos | $E_{0,5}$ | $E_1$ | $E_2$ | $E_4$ |
|---|---|---:|---:|---:|---:|---:|
| G4 | R1 | 79 | 2,7975 | 2,2950 | 1,2900 | 0 |
| G4 | R2 | 79 | 1,9371 | 0,6242 | 0 | 0 |
| G4 | R3 | 79 | 0 | 0 | 0 | 0 |
| G4 | R4 | 79 | 1,8330 | 0,4159 | 0 | 0 |
| G4 | R5 | 79 | 2,9802 | 2,7104 | 2,1708 | 1,0916 |
| G5 | R1 | 52 | 2,1975 | 1,6950 | 0,6900 | 0 |
| G5 | R2 | 52 | 1,2871 | 0 | 0 | 0 |
| G5 | R3 | 52 | 0 | 0 | 0 | 0 |
| G5 | R4 | 52 | 1,1830 | 0 | 0 | 0 |
| G5 | R5 | 52 | 2,3302 | 2,0604 | 1,5208 | 0,4416 |

Os valores de G4 e G5 não são previsões validadas: são limites finitos condicionados aos casos observados. Em particular, o padrão de zeros de R3 não é uma propriedade da representação fora da métrica, das escalas e da amostra declaradas. A PCA de R5 recebe as coordenadas de máscara de R4 durante o ajuste, mas a projeção não preserva automaticamente a recuperabilidade da ausência; essa propriedade não foi certificada separadamente.

A coincidência integral dos valores de $E_1$ de G1 e G4 é verificável nos pares testemunha, mas não vale para todos os casos. Entre as 79 estadas com ambos os alvos observados, 62 têm valores G1 e G4 iguais e 17 têm valores diferentes. Como os vetores representacionais dependem apenas da janela de entrada, a igualdade dos alvos nos pares abaixo reproduz também a mesma distância e o mesmo testemunho:

| Representação | testemunha G1/G4 em $L=1$ | $d_{L1}$ do par G1/G4 | valores G1 do par | valores G4 do par | testemunha G5 em $L=1$ | $d_{L1}$ do par G5 | valores G5 do par |
|---|---|---:|---|---|---|---:|---|
| R1 | `[32119961, 32391858]` | 2,010000 | 7,2; 0,6 | 7,2; 0,6 | `[32119961, 32391858]` | 2,010000 | 5,9; 0,5 |
| R2 | `[32119961, 39880770]` | 5,251513 | 7,2; 0,7 | 7,2; 0,7 | — | — | — |
| R3 | — | — | — | — | — | — | — |
| R4 | `[32119961, 39880770]` | 5,668180 | 7,2; 0,7 | 7,2; 0,7 | — | — | — |
| R5 | `[32119961, 39880770]` | 1,079211 | 7,2; 0,7 | 7,2; 0,7 | `[32119961, 39880770]` | 1,079211 | 5,9; 0,7 |

Para G5, os pares só são emitidos quando atingem o máximo no limiar indicado; a ausência de testemunha em R2 e R4 não significa que o alvo G5 seja inexistente. Em R5, a diferença G5 é $|5,9-0,7|=5,2$ e, com $d_{L1}=1,079211251449\ldots$, resulta $E_1=(5,2-d_{L1})/2=2,060394374275\ldots$. A coincidência G1/G4 é, portanto, uma propriedade dos registros testemunha desta amostra, não uma identidade entre as definições dos alvos nem uma conclusão transferível para outra coorte.

### 7.2. Protocolo temporal e casos efetivos

A divisão contém 59 sujeitos no treino, 20 na validação e 20 no teste. A tabela separa observados, censurados e ausentes ou insuficientes; ela impede que os 86 casos de G1 sejam confundidos com 99 sujeitos ou com 90 observações distribuídas uniformemente.

| Alvo | Regime | Treino | Validação | Teste | Total observado |
|---|---|---:|---:|---:|---:|
| G0 | retrospectivo 0–6 h | 48/0/11 | 12/0/8 | 12/0/8 | 72 |
| G1 | parcial 0–24 h | 50/9/0 | 16/4/0 | 20/0/0 | 86 |
| G4 | prospectivo 6–24 h | 45/9/5 | 15/4/1 | 19/0/1 | 79 |
| G5 | prospectivo 24–48 h | 32/26/1 | 12/8/0 | 8/12/0 | 52 |

Em cada célula, a ordem é observados/censurados/ausentes ou insuficientes. O alvo G1 inclui a janela de entrada e, portanto, não é uma previsão exclusivamente futura. G4 e G5 não usam observações futuras nas entradas; sua redução de casos observados decorre da ausência de medidas ou da censura pela alta da UTI.

### 7.3. Geometria e sensibilidade à dimensão

R3 obteve $E_L=0$ na geometria L1 declarada, mas essa conclusão depende do espaço e das escalas. A tabela apresenta a dimensão, a mediana das distâncias L1 e o número de pares com distância L1 até 1, além de $E_1$ em quatro geometrias.

| Representação | Dimensão | mediana L1 | pares L1≤1 | $E_1$ L1 | $E_1$ L1/d | $E_1$ L2 | $E_1$ L2/√d |
|---|---:|---:|---:|---:|---:|---:|---:|
| R1 | 10 | 19,016 | 4 | 2,2950 | 5,8213 | 2,6632 | 4,5772 |
| R2 | 50 | 80,171 | 0 | 0,6242 | 6,2042 | 2,4157 | 4,9098 |
| R3 | 60 | 111,000 | 0 | 0 | 6,8904 | 1,3198 | 6,1326 |
| R4 | 70 | 85,172 | 0 | 0,4159 | 6,5459 | 2,4018 | 5,3018 |
| R5 | 5 | 28,426 | 4 | 2,7104 | 3,1421 | 2,9275 | 3,1058 |

As distâncias foram calculadas sobre as coordenadas já escaladas pela especificação declarada. A normalização L1/d e L2/√d altera substancialmente a ordenação e elimina o zero de R3. Em uma análise adicional com todas as escalas unitárias, os valores $E_1$ de L1/d para R1–R4 foram, respectivamente, 0,7500, 0,4610, 1,1653 e 1,3862. Isso não escolhe a geometria vencedora: mostra que a comparação exige escalas e métricas justificadas antes da leitura dos resultados.

Na L1 escalada, os pares testemunha de $E_1$ foram `[32119961, 32391858]` para R1, `[32119961, 39880770]` para R2, R4 e R5, e nenhum par para R3. O número de pares com distância até 1 foi, respectivamente, 4, 0, 0, 0 e 4. Esses testemunhos e as distribuições completas de distância são mantidos como parte do resultado auditável.

### 7.4. Comparação com Ridge

| Representação | MAE constante | MAE Ridge | RMSE Ridge | maior erro Ridge |
|---|---:|---:|---:|---:|
| R1 | 1,4914 | 0,8084 | 1,5280 | 6,1728 |
| R2 | 1,4914 | 0,6694 | 1,4066 | 5,7991 |
| R3 | 1,4914 | 1,2690 | 2,1489 | 6,2689 |
| R4 | 1,4914 | 0,7380 | 1,4463 | 5,7777 |
| R5 | 1,4914 | 1,0580 | 2,1669 | 6,9974 |

O menor MAE foi obtido por R2, seguido de R4 e R1. R3, apesar de ter $E_L=0$, ficou próximo da linha de base e foi pior que as representações estatísticas no teste. Essa divergência mostra que $E_L$ e MAE respondem a perguntas distintas: o primeiro procura pares próximos com alvos discrepantes; o segundo mede uma regra preditiva ajustada em uma divisão específica.

### 7.5. POM e certificado

| Quantidade | Resultado |
|---|---:|
| Históricos no kernel global | 8 |
| Estados observacionais distintos | 341 |
| Massa exata de cada linha | 1 |
| Limite inferior global | $1/20$ |
| Limite superior global | $1/20$ |
| Gap exato | 0 |
| Maior cota superior entre pares | 0,05 |
| Pares analisados | 28 |
| Subconjuntos não vazios avaliados | 255 de 255 |
| Ordens de cardinalidade avaliadas pelo perfil | $k=1,\ldots,8$ |
| Ordem crítica global | $\kappa_{\mathrm{obs}}=2$ |
| Razão risco global / cota de cardinalidade 2 | 1,0 |

O limite global e o limite do par testemunha foram ambos exatamente $1/20$, com gap zero. O par testemunha foi [30585761, 30665396]; todos os 28 subproblemas de dois históricos tiveram certificados exatos. A mistura menos favorável global concentrou massa $5/6$ e $1/6$ nesse mesmo par. Portanto, nesta instância, há um certificado inferior correspondente para o par, e não apenas igualdade entre cotas superiores:
 
$$
\mathfrak O_2=\mathcal S=\frac{1}{20}.
$$
 
O perfil completo abrange todas as cardinalidades $k=1,\ldots,8$ e atingiu o risco global já em $k=2$, com ordem crítica global $\kappa_{\mathrm{obs}}=2$. Portanto, o domínio do perfil é o conjunto de cardinalidades $\{1,2,\ldots,8\}$; a ordem crítica é um índice, não um intervalo de cardinalidade.

Para cardinalidades de 3 a 8, o perfil também permaneceu exatamente em $1/20$; os campos racionais do perfil confirmam a coincidência entre limites inferior e superior. O resultado é condicional ao kernel artificial, à quantização, às probabilidades fixadas e aos oito históricos selecionados. Não é uma estimativa de risco clínico.

### 7.6. Sensibilidade estocástica

Foram executados 21 cenários previamente declarados. Após o reparo racional dos decodificadores ativos e a reexecução dos certificados, um cenário apresentou excesso coletivo certificado e os outros 20 apresentaram igualdade certificada entre o risco global e a maior cota superior pareada. Não restou cenário inconclusivo nesta matriz; a classificação não deve ser extrapolada para kernels ou subconjuntos não declarados.

| Cenário | Alvo | $n$ | Estados | Subconjuntos | $S$ | $O_2$ | Classificação |
|---|---|---:|---:|---:|---:|---:|---|
| base | G1 | 8 | 341 | 37 | 0,050000 | 0,050000 | igualdade certificada |
| sem mascaramento | G1 | 8 | 341 | 37 | 0,000250 | 0,000250 | igualdade certificada |
| sem ruído | G1 | 8 | 341 | 37 | 0,050000 | 0,050000 | igualdade certificada |
| mascaramento alto | G1 | 8 | 341 | 37 | 0,060000 | 0,060000 | igualdade certificada |
| ruído alto | G1 | 8 | 341 | 37 | 0,050000 | 0,050000 | igualdade certificada |
| históricos intermediários | G1 | 8 | 371 | 255 | 0,035769 | 0,034000 | excesso coletivo certificado |
| históricos finais | G1 | 8 | 267 | 37 | 0,483333 | 0,483333 | igualdade certificada |
| escala do alvo dobrada | G1 | 8 | 341 | 37 | 0,025000 | 0,025000 | igualdade certificada |
| quantização fina | G1 | 8 | 357 | 37 | 0,050000 | 0,050000 | igualdade certificada |
| quantização grosseira | G1 | 8 | 283 | 37 | 0,050000 | 0,050000 | igualdade certificada |
| históricos quatro | G1 | 4 | 185 | 15 | 0,022000 | 0,022000 | igualdade certificada |
| históricos seis | G1 | 6 | 245 | 63 | 0,050000 | 0,050000 | igualdade certificada |
| alvo G0 retrospectivo | G0 | 8 | 432 | 255 | 0,024000 | 0,024000 | igualdade certificada |
| alvo G4 prospectivo | G4 | 8 | 341 | 255 | 0,050000 | 0,050000 | igualdade certificada |
| alvo G5 prospectivo | G5 | 8 | 300 | 255 | 2,700000 | 2,700000 | igualdade certificada |
| dimensão creatinina | G1 | 8 | 15 | 37 | 0,150000 | 0,150000 | igualdade certificada |
| dimensão creatinina+BUN | G1 | 8 | 83 | 37 | 0,150000 | 0,150000 | igualdade certificada |
| domínio BUN | G1 | 8 | 18 | 37 | 0,150000 | 0,150000 | igualdade certificada |
| domínio diurese | G1 | 8 | 6 | 37 | 0,550000 | 0,550000 | igualdade certificada |
| escala reduzida | G1 | 8 | 341 | 37 | 0,100000 | 0,100000 | igualdade certificada |
| escala heterogênea | G1 | 8 | 341 | 37 | 0,054545 | 0,054545 | igualdade certificada |

Nas linhas com 37 subconjuntos foram avaliados os indivíduos, os pares e o conjunto global; nas linhas com 15, 63 ou 255, o perfil foi exaustivo. Os números decimais são apresentações das cotas; as frações dos certificados e os resíduos exatos permanecem nos artefatos publicados. A classificação final é: 1 cenário com excesso coletivo certificado, 20 com igualdade certificada e 0 inconclusivos. A frequência descritiva de excesso coletivo certificado é $1/21$ nesta matriz pré-especificada, não uma probabilidade clínica.

### 7.7. Reprodução independente da obstrução coletiva

O cenário `históricos intermediários` foi publicado como um problema finito completo e verificado por um módulo independente que não chama o otimizador. Ele usa oito históricos, 371 estados observacionais, escala unitária para os oito alvos, mascaramento $1/5$, ruído total $1/10$ distribuído entre os vizinhos de um bin e enumeração de todos os 255 subconjuntos não vazios. A entrada R7, o alvo e o identificador são:

| `stay_id` | R7 = (creatinina, ureia, diurese) | alvo |
|---:|---|---:|
| 34531557 | (13, 21, 2) | 1,3 |
| 34578020 | (9, 17, 1) | 0,9 |
| 34617352 | (16, 14, 3) | 2,0 |
| 34629895 | (8, 17, 4) | 0,8 |
| 35009126 | (2, 14, 0) | 0,3 |
| 35026312 | (9, 15, 2) | 0,9 |
| 35128235 | (8, 16, 4) | 0,8 |
| 35258379 | (7, 13, 2) | 0,8 |

O maior limite superior entre pares é exatamente $17/500=0,034$, testemunhado por `[34617352, 35009126]`. O risco global do conjunto de oito é certificado exatamente, com gap primal–dual zero:

$$
\mathcal S=\frac{1198989}{33520000}=0,035769361575179\ldots,
$$

e a separação rigorosa em relação aos pares é

$$
\mathcal S-\mathcal U_2=\frac{59309}{33520000}=0,001769361575179\ldots>0.
$$

O perfil racional exato, com limites inferior e superior coincidentes em cada ordem publicada, foi:

| $k$ | $\mathfrak O_k$ exato | testemunho do perfil |
|---:|---:|---|
| 1 | $0$ | — |
| 2 | $17/500$ | `[34617352, 35009126]` |
| 3 | $284741/8100000$ | `[34617352, 35009126, 35258379]` |
| 4 | $297389/8380000$ | `[34617352, 35009126, 35128235, 35258379]` |
| 5 | $1198989/33520000$ | `[34617352, 35009126, 35026312, 35128235, 35258379]` |
| 6 | $1198989/33520000$ | mesmo subconjunto mínimo |
| 7 | $1198989/33520000$ | mesmo subconjunto mínimo |
| 8 | $1198989/33520000$ | mesmo subconjunto mínimo |

Há duas ordens distintas neste perfil. A ordem de emergência coletiva é definida por

$$
k_{\mathrm{em}}=\min\{k:\mathfrak O_k>\mathfrak O_2\},
$$

e vale $k_{\mathrm{em}}=3$, pois $284741/8100000>17/500$. A ordem crítica global é definida corretamente por

$$
\kappa_{\mathrm{obs}}=\min\{k:\mathfrak O_k=\mathcal S\},
$$

e vale $\kappa_{\mathrm{obs}}=5$. Portanto, a emergência não deve ser confundida com a saturação do risco global. A razão entre $\mathcal S$ e a cota superior pareada é aproximadamente $1,05204$, ou excesso relativo mínimo de $5,204\%$. A verificação independente confirmou as massas de linha, a factibilidade do decodificador, o simplex da mistura dual, as capacidades dualizadas, os resíduos e o gap zero para os certificados global e dos testemunhos do perfil.

### 7.8. Estrutura de suporte e rede de restrições

Para não reduzir a obstrução coletiva a uma única comparação numérica, foram calculados descritores da estrutura do kernel. Eles não são condições necessárias ou suficientes: apenas resumem a instância finita e ajudam a formular hipóteses para estudos posteriores.

| Descritor | Kernel principal | Cenário coletivo |
|---|---:|---:|
| dimensão do espaço de estados | 341 | 371 |
| tamanho mínimo/máximo do suporte por histórico | 1/64 | 64/64 |
| pares com interseção de suporte | 28/28 | 28/28 |
| Jaccard médio dos suportes | 0,046920 | 0,076648 |
| massa de sobreposição média $\sum_v\min(K_i(v),K_j(v))$ | $123/3500$ | $241/7000$ |
| arestas da rede de restrições | 28 | 28 |
| componentes conexas | 1 | 1 |
| grau mínimo/máximo | 7/7 | 7/7 |
| mistura menos favorável: tamanho do suporte | 2 | 5 |

Nos dois kernels, a rede de interseção é completa, e portanto não há evidência de uma topologia de estrela simples; o padrão observado é uma rede densa. A massa média de sobreposição diminuiu de $123/3500\approx0,035143$ no kernel principal para $241/7000\approx0,034429$ no cenário coletivo, enquanto o Jaccard médio aumentou de $0,046920$ para $0,076648$. Não há contradição: a primeira quantidade soma, par a par, o mínimo das massas de probabilidade em cada estado; o Jaccard é uma razão baseada nos suportes não nulos. O cenário coletivo combina Jaccard maior, suportes homogêneos e uma mistura menos favorável apoiada em cinco históricos, mas essa associação é descritiva e não estabelece que qualquer desses atributos cause obstrução coletiva. A seleção de futuros exemplos deve separar, em dados independentes, sobreposição de suporte, heterogeneidade dos alvos, escalas, dimensão da ação e conectividade da rede.

### 7.9. Falhas controladas

O estado limpo não acionou nenhum contrato. As mutações foram detectadas da seguinte forma:

| Mutação | Contrato acionado |
|---|---|
| conversão de unidade | faixa ou unidade |
| ausência convertida em zero | faixa ou unidade |
| vazamento futuro | futuro e ordem temporal |
| duplicação | duplicidade, ordem temporal e colisão |
| reordenação | ordem temporal |
| associação incorreta | associação |
| ruído inválido | qualidade |
| colisão de compressão | colisão |
| marcador de artefato alterado | integridade do artefato |
| omissão de proveniência | proveniência |
| mutação simultânea | múltiplos contratos |

Essa matriz confirma que os contratos respondem às mutações que foram desenhadas para atingir. Ela não informa a frequência, a cobertura ou a gravidade das falhas no processo clínico original.

## 8. Discussão

### 8.1. Interpretação principal

O experimento mostra que uma representação pode ter comportamento distinto sob quatro critérios: o limite minimax $E_L$, o módulo de oscilação $\omega$, o desempenho de um preditor e a auditabilidade semântica. R3 teve $E_L=0$ na L1 escalada, mas seu módulo $\omega$ cresceu para 0,5 em raio 4 e não obteve o menor MAE. Quando a distância foi normalizada pela dimensão ou substituída por L2, R3 deixou de apresentar o mesmo comportamento. R2 teve o melhor MAE no teste, mas não o menor limite em todas as geometrias. Não há contradição: os critérios e as geometrias operam sobre objetos diferentes.

O POM produziu um resultado negativo na instância principal: a mistura menos favorável global foi suportada por um par e o perfil completo dos 255 subconjuntos atingiu $\mathcal S$ em $k=2$. A análise de sensibilidade também encontrou uma configuração com excesso coletivo certificado, cujo perfil exato tem emergência em $k=3$ e saturação global em $k=5$. Assim, nenhum dos dois comportamentos deve ser promovido a uma afirmação universal sobre o POM; ambos são propriedades dos kernels, das escalas e dos históricos declarados.

### 8.2. Posicionamento da contribuição

As ferramentas matemáticas utilizadas — distância L1, otimização minimax finita, aritmética racional, regressão Ridge e análise de pares — são clássicas. A formulação como decisão sob perda máxima tem antecedentes em Wald [6], na teoria de jogos e decisões estatísticas de Blackwell e Girshick [7] e na síntese moderna de Berger [8]; o teorema geral de Sion [9] fornece um enquadramento minimax mais amplo, embora o cálculo deste artigo seja finito. A EAL funciona como uma organização de contratos para histórico, representação, alvo, proveniência e evidência [10]. O POM funciona como uma forma operacional de registrar o risco global, as restrições por subfamílias e a ordem crítica em um problema finito.

O resultado específico deste estudo é a instância empírica completa: seleção de históricos tipados, separação temporal, representação explícita de ausência, cálculo de $E_L$, comparação preditiva, kernel racional, certificado e matriz de falhas. Isso é uma contribuição metodológica incremental e auditável, não uma reivindicação de teoria geral ou de prioridade sobre seus componentes clássicos.

A caracterização de estrelas heterogêneas é uma contribuição matemática separada e deliberadamente estreita: fornece um perfil fechado, uma classificação de testemunhas e constantes exatas dentro de uma classe finita declarada. Ela não é uma propriedade inferida dos dados renais, não substitui o LP do kernel denso e não sustenta uma afirmação clínica. Seu papel no presente artigo é fornecer um controle analítico positivo contra o qual a linguagem de perfil e ordem crítica pode ser testada sem confundir uma classe exatamente resolvida com a instância aplicada.

### 8.3. Comparação entre critérios

O POM foi comparado com seus controles mais próximos no mesmo estudo, sem sugerir que eles respondam à mesma pergunta:

| Critério | Objeto | O que informa | Limitação |
|---|---|---|---|
| POM global | todos os históricos do kernel | cota minimax sob a família completa de restrições | depende do kernel e do espaço de ações |
| análise pareada $\mathfrak O_2$ | subconjuntos de dois históricos | se pares são suficientes na instância | pode perder obstruções coletivas |
| perfil $\mathfrak O_k$ | cardinalidades $k=1,\ldots,n$ | ordem crítica e menor testemunho | custo cresce exponencialmente na enumeração |
| $E_L$ | pares próximos na representação | obstrução geométrica finita sob Lipschitz | não modela o kernel estocástico do POM |
| $\omega(r)$ | pares dentro de um raio | oscilação empírica local | não é uma cota preditiva nem global |
| Ridge/MAE | regra ajustada e teste por paciente | desempenho convencional de previsão | não certifica impossibilidade minimax |
| sobreposição de suportes | distribuições das linhas de $K$ | conectividade e compartilhamento de estados | é descritiva; não implica obstrução |

Assim, a informação adicional do POM aparece quando o valor global certificado excede a melhor cota superior pareada, como no testemunho de cardinalidade cinco, e quando o perfil identifica a emergência anterior em cardinalidade três. Não foi feita uma reivindicação de superioridade sobre todos os estimadores minimax existentes; a comparação rigorosa realizada é entre o LP finito global, a restrição pareada e o perfil exaustivo da mesma instância.

### 8.4. Limitações

O conjunto contém apenas 100 pacientes e não sustenta inferência populacional, validação clínica ou avaliação de desempenho hospitalar. O alvo G1 é uma medida observada de creatinina, não o estado renal latente. Os dados não permitem determinar o tempo real de aquisição nem a disponibilidade legítima. As escalas geométricas foram declaradas para a execução, mas não calibradas externamente.

R1–R3 codificam ausência como zero sem máscara explícita; R4 torna a ausência observável, mas não identifica seu mecanismo; R5 pode perder essa informação na projeção PCA e não recebeu uma certificação de recuperabilidade da máscara. A divisão de treino e teste é pequena e os tamanhos efetivos variam por alvo. O POM utiliza um kernel controlado, não estimado da prática clínica; os 255 subconjuntos do problema principal e do cenário positivo foram avaliados, e os certificados global e dos testemunhos do perfil positivo têm gap zero. Alguns subconjuntos não testemunhais do arquivo de detalhes permanecem apenas intervalares, mas não alteram os valores extremos publicados do perfil. A matriz de sensibilidade tem 21 cenários e não cobre todos os kernels possíveis. A interface EAL--POM não prova que o kernel controlado seja a lei de um processo longitudinal real, nem que o risco seja perda de informação em sentido universal: o valor depende do alvo, da escala, da perda, da classe de ações e da família de históricos. As falhas são sintéticas e conhecidas pelo desenvolvimento; não houve um conjunto independente de falhas. A auditoria de rede permaneceu inconclusiva porque nenhum contrato de transporte entre esquemas foi pré-especificado.

## 9. Reprodutibilidade e governança

O pipeline registra parâmetros, identificadores dos itens, contagens de coorte, estados semânticos, hashes da fonte, resultados numéricos, certificados e gráficos. A execução pode ser repetida com o conjunto de dados disponível e produz testes automatizados de finitude do kernel, soma exata das linhas, monotonicidade, validação dos códigos, verificação dos hashes oficiais e auditoria independente dos certificados positivos. O custo combinatório explícito é a enumeração de 255 subconjuntos por perfil de oito históricos, além dos perfis menores e das avaliações de sensibilidade; na execução reportada, a matriz completa levou 171,90 segundos na máquina de análise.

Os artefatos necessários à inspeção e à reprodução são distribuídos com o estudo:

| Conteúdo | Artefatos |
|---|---|
| código de execução e verificação | `mimic_iv/main.py`, `mimic_iv/src/` |
| kernel e certificados racionais positivos | `mimic_iv/results/pom_positive_kernel.json`, `pom_positive_certificates.json` |
| perfil e subconjuntos derivados | `mimic_iv/results/pom_positive_profile.csv`, `pom_positive_subsets.csv` |
| coorte, alvos e recuperabilidade | `mimic_iv/results/cohort.csv`, `targets.csv`, `recoverability.csv` |
| manifesto de proveniência e hashes | `mimic_iv/results/provenance_manifest.json`, `mimic_iv_demo/mimic-iv-clinical-database-demo-2.2/SHA256SUMS.txt` |

Com o conjunto autorizado disponível, a reprodução é executada por `python3 mimic_iv/main.py --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2`; a verificação independente do cenário positivo usa `src.independent_pom.verify_published_problem` sobre `pom_positive_kernel.json`. Os arquivos derivados não substituem as condições de acesso e governança do MIMIC-IV.

Reprodutibilidade computacional não equivale a autenticidade da coleta. Um replay confirma que o procedimento reproduz uma saída a partir dos artefatos disponíveis; não prova que a execução hospitalar original consultou somente as fontes autorizadas. Por isso, o artigo separa conformidade estrutural, evidência de proveniência e validade clínica.

Qualquer uso de dados clínicos deve respeitar as condições de acesso, desidentificação e governança aplicáveis à fonte. Os resultados aqui apresentados não devem ser usados para decisão assistencial, triagem, prognóstico ou comparação entre instituições.

## 10. Conclusão

Uma aplicação finita da EAL ao MIMIC-IV Clinical Database Demo selecionou 99 estadas de UTI e encontrou 86 alvos G1 observados. R3 apresentou $E_L=0$ na L1 escalada, mas a comparação geométrica mostrou sensibilidade à dimensão e à métrica, enquanto R2 obteve o menor MAE Ridge no teste. O POM, calculado em oito históricos com kernel racional controlado, teve risco global $1/20$, gap zero, par testemunha com o mesmo risco e perfil completo sem excesso coletivo na instância principal. Um dos 21 cenários de sensibilidade apresentou excesso coletivo certificado: $\mathfrak O_3=284741/8100000$, $\mathfrak O_4=297389/8380000$ e $\mathfrak O_5=\mathcal S=1198989/33520000$, todos com gap zero nos certificados do perfil. A diferença em relação à cota pareada é $59309/33520000$.

O resultado mais defensável é de viabilidade e delimitação: contratos temporais, semânticos e de proveniência podem ser executados junto com limites geométricos e certificados minimax finitos. O estudo não demonstra superioridade clínica, generalização populacional, validade do tempo de aquisição ou eficácia contra falhas naturais. Uma avaliação posterior exigiria mais históricos, escalas pré-registradas, kernels empiricamente justificáveis, contratos de transporte explícitos e validação independente.

---

**Disponibilidade dos dados e do procedimento.** A fonte é o MIMIC-IV Clinical Database Demo, disponibilizado pelo PhysioNet. A execução analítica, os parâmetros, as tabelas, os certificados e os gráficos são mantidos junto ao estudo para permitir inspeção e reprodução sob as condições de acesso aplicáveis.

## Referências

1. Johnson, A. E. W.; Bulgarelli, L.; Shen, L.; et al. *MIMIC-IV, a freely accessible electronic health record dataset*. **Scientific Data**, 10, 1, 2023. DOI: [10.1038/s41597-022-01899-x](https://doi.org/10.1038/s41597-022-01899-x).
2. PhysioNet. *MIMIC-IV Clinical Database Demo*, versão 2.2. Recurso de dados e documentação: [physionet.org/content/mimic-iv-demo/2.2](https://www.physionet.org/content/mimic-iv-demo/2.2/).
3. Hoerl, A. E.; Kennard, R. W. *Ridge Regression: Biased Estimation for Nonorthogonal Problems*. **Technometrics**, 12(1), 55–67, 1970. DOI: [10.1080/00401706.1970.10488634](https://doi.org/10.1080/00401706.1970.10488634).
4. Pedregosa, F.; Varoquaux, G.; Gramfort, A.; et al. *Scikit-learn: Machine Learning in Python*. **Journal of Machine Learning Research**, 12, 2825–2830, 2011. [jmlr.org/papers/v12/pedregosa11a.html](https://www.jmlr.org/papers/v12/pedregosa11a.html).
5. McShane, E. J. *Extension of range of functions*. **Bulletin of the American Mathematical Society**, 40(12), 837–842, 1934. DOI: [10.1090/S0002-9904-1934-05978-0](https://doi.org/10.1090/S0002-9904-1934-05978-0).
6. Wald, A. *Statistical Decision Functions*. New York: John Wiley & Sons, 1950.
7. Blackwell, D.; Girshick, M. A. *Theory of Games and Statistical Decisions*. New York: John Wiley & Sons, 1954.
8. Berger, J. O. *Statistical Decision Theory and Bayesian Analysis*. 2. ed. New York: Springer, 1985. DOI: [10.1007/978-1-4757-4286-2](https://doi.org/10.1007/978-1-4757-4286-2).
9. Sion, M. *On general minimax theorems*. **Pacific Journal of Mathematics**, 8(1), 171–176, 1958. DOI: [10.2140/pjm.1958.8.171](https://doi.org/10.2140/pjm.1958.8.171).
10. Especificação para Auditoria Longitudinal (EAL). *Especificação para auditoria de representações longitudinais*. Manuscrito teórico não publicado, 2026.
