---
title: 'Obstruções Coletivas Certificadas em Representações Longitudinais: Validação Empírica no PhysioNet/CinC Challenge 2012'
lang: pt-BR
status: 'preprint'
keywords: [recuperabilidade, decisão minimax, obstruções coletivas, dados longitudinais, PhysioNet, mortalidade hospitalar]
---

# Obstruções Coletivas Certificadas em Representações Longitudinais: Validação Empírica no PhysioNet/CinC Challenge 2012

## Resumo

Este artigo apresenta uma auditoria empírica de obstruções coletivas na recuperação de um alvo escalar a partir de representações longitudinais. O estudo usa o conjunto A do PhysioNet/CinC Challenge 2012, com observações das primeiras 24 horas e o desfecho binário de óbito hospitalar. Para cada bloco de oito históricos, construímos um kernel estocástico por frequências de estados quantizados realmente observados e o comparamos com um controle determinístico baseado na última observação disponível. A recuperabilidade é avaliada por risco minimax com perda absoluta, e uma obstrução coletiva é certificada somente quando o limite inferior do risco global excede o limite superior de todos os pares. Com amostragem estratificada, o protocolo estocástico produziu certificado coletivo em 20/20 blocos e 99/100 blocos em duas execuções; a amostragem aleatória simples produziu 69/100 e a estratificada disjunta 100/100. O controle determinístico não produziu certificados. Uma regra histórica de substituição, mantida apenas para auditoria, alterou 30 dos 100 blocos. Essas frequências não são estimativas de uma prevalência natural de obstruções: dependem do protocolo, do tamanho dos blocos e da sobreposição dos suportes. O resultado de interesse é a existência de certificados verificáveis, com o controle negativo correspondente. O estudo não demonstra que o processo clínico seja aleatório, nem utilidade clínica, nem perda universal de informação. O objetivo é fornecer uma validação computacional reproduzível de que certificados de obstrução coletiva podem ser calculados em dados longitudinais reais.

Em uma permutação exata dos 20 blocos principais, preservando a composição de desfechos e mantendo os kernels fixos, a mediana de $\Delta_-$ observada foi 0,0514864, contra 0,0543077 nas 1.380 atribuições nulas; a mediana dos p-valores unilaterais foi 0,671429. O resultado não sustenta especificidade em relação ao desfecho neste desenho.

**Palavras-chave:** recuperabilidade; decisão minimax; representação longitudinal; obstrução coletiva; dados de UTI; auditoria de informação.

## Abstract

This paper presents an empirical audit of collective obstructions in scalar-target recovery from longitudinal representations. The study uses set A of the PhysioNet/CinC Challenge 2012, restricting input to the first 24 hours and using in-hospital death as a binary outcome. For each block of eight histories, we construct a stochastic kernel from frequencies of actually observed quantized states and compare it with a deterministic last-observation control. Recoverability is evaluated through minimax absolute risk, and a collective obstruction is certified only when the lower bound of global risk exceeds the upper bound of every pairwise risk. Under stratified sampling, the stochastic protocol produced certificates in 20/20 blocks and 99/100 blocks in two runs; simple random sampling produced 69/100 and disjoint stratified sampling 100/100. The deterministic control produced no certificates. A historical replacement rule, retained only for audit, altered 30 of 100 blocks. These frequencies are not estimates of a natural prevalence of obstructions: they depend on the imposed protocol, block size, and support overlap. The central evidence is the existence and independent verification of strict certificates with the corresponding negative control. The study does not test the heterogeneous-star theorem, does not show that the clinical process is random, and does not establish clinical utility or universal information loss. The purpose is to provide a reproducible computational validation that general finite-POM collective-obstruction certificates can be computed on real longitudinal records.

In an exact permutation analysis of the 20 primary blocks, preserving within-block outcome counts and keeping kernels fixed, the observed median $\Delta_-$ was 0.0514864 versus 0.0543077 across 1,380 null assignments; the median one-sided permutation p-value was 0.671429. This design does not support outcome specificity.

## 1. Introdução

Uma representação longitudinal pode preservar informação suficiente para uma tarefa e, ao mesmo tempo, dificultar a recuperação de outro alvo. Essa afirmação precisa ser separada de uma avaliação de desempenho preditivo. O problema aqui é mais específico: dado um conjunto finito de históricos, uma representação, um alvo escalar e uma classe de ações, qual é o menor risco que qualquer recuperador pode garantir?

O risco minimax responde a essa pergunta no pior caso sobre os históricos considerados. A comparação entre o risco global e o maior risco de pares permite testar uma obstrução coletiva: uma incompatibilidade que não é explicada por nenhum par isolado. O teste é particularmente útil como diagnóstico de representação, mas não é uma medida universal de informação e não substitui avaliação clínica.

O objetivo deste estudo é verificar se o cálculo do POM finito geral pode ser realizado sobre dados longitudinais reais, com um protocolo explícito e um controle negativo determinístico. O estudo não testa o teorema específico das estrelas heterogêneas: nenhuma redução dos dados a uma estrela é assumida ou demonstrada. Não se pretende estimar uma lei clínica de ruído, comparar modelos preditivos ou demonstrar benefício assistencial.

## 2. Dados e escopo

O conjunto A do PhysioNet/CinC Challenge 2012 contém 4.000 registros de pacientes de UTI, com séries temporais nas primeiras 48 horas e desfechos de treinamento disponíveis. A página oficial do desafio documenta a estrutura dos registros, os desfechos e a codificação de valores ausentes. A análise utiliza apenas os 4.000 registros do conjunto A e o arquivo de desfechos correspondente.

O alvo é `In-hospital_death`, codificado como $g_i\in\{0,1\}$. Foram selecionados 3.994 registros com pelo menos uma observação válida dentro da janela de 0 a 24 horas para o conjunto de parâmetros utilizado. O código `-1`, usado para ausência de observação, foi excluído e não foi convertido em zero. A unidade de análise é o histórico individual; não há imputação clínica nem inferência para registros sem desfecho.

O estudo não usa os conjuntos B e C, não reivindica representatividade populacional e não interpreta o desfecho como uma decisão clínica a ser automatizada.

### 2.1. Unidade de dados e contrato de parsing

Cada registro é representado por uma tupla

$$
r=(\operatorname{id}(r),\mathcal O(r),g(r)),
$$

em que $\operatorname{id}(r)$ é o identificador inteiro do registro, $\mathcal
O(r)$ é uma sequência de observações e $g(r)\in\{0,1\}$ é o desfecho. Cada
observação tem a forma

$$
o=(\tau,p,x),
$$

com tempo $\tau$ em minutos, parâmetro textual $p$ e valor real $x$. O arquivo de
desfechos é indexado por `RecordID`; somente registros com uma linha correspondente
e desfecho binário são carregados.

O tempo textual `HH:MM` é convertido por

$$
\tau=60H+M,
$$

exigindo $H\geq 0$ e $0\leq M<60$. Uma célula vazia ou com valor numérico $-1$ é
tratada como ausência e removida. Outros números são preservados como valores reais;
não há imputação, normalização por paciente ou substituição de ausência por zero.
Linhas malformadas e cabeçalho inesperado são erros de entrada. Parâmetros fora de
$P$ podem permanecer no registro bruto, mas são excluídos pelo filtro da janela;
não são convertidos em outro parâmetro nem usados implicitamente.

Para uma janela de $T$ horas e um conjunto de parâmetros $P$, a sequência válida é

$$
W_{T,P}(r)=\{(\tau,p,x)\in\mathcal O(r):\tau<60T\ \text{e}\ p\in P\}.
$$

O corte é estrito: uma observação exatamente em $60T$ minutos não entra. O registro
é elegível se e somente se $W_{T,P}(r)\neq\varnothing$. Essa regra explica tanto o
número de registros elegíveis quanto a possibilidade de um cenário de sensibilidade
ter uma população ligeiramente diferente.

### 2.2. Estados observáveis e quantização

Cada parâmetro $p$ possui um passo positivo $\delta_p$. O estado associado a uma
observação válida é

$$
\phi_p(x)=\bigl(p,\operatorname{round}(x/\delta_p)\bigr).
$$

Na implementação Python, `round` é aplicado ao número de ponto flutuante e o
resultado é convertido para inteiro; portanto, empates exatamente no meio seguem a
regra de arredondamento para o par da linguagem. Esse detalhe deve ser preservado
para reproduzir estados limítrofes. A ordem do alfabeto $\mathcal V_B$ de um bloco
$B$ é a ordem lexicográfica crescente dos pares $(p,q)$ que aparecem no bloco.

O alfabeto é local ao bloco: estados ausentes em todos os históricos daquele bloco
não recebem coluna. Isso não altera o risco, pois todas as probabilidades dessas
colunas seriam zero.

### 2.3. Algoritmo de carregamento

O carregamento pode ser reconstruído pelo seguinte algoritmo. O campo `RecordID` da
própria série temporal é lido como uma observação comum, mas não entra nos estados
porque não pertence ao conjunto $P$ de parâmetros auditados.

```text
CARREGAR_TREINAMENTO(diretório, arquivo_de_desfechos):
    outcomes = ler CSV do arquivo de desfechos
    exigir a coluna RecordID

    registros = []
    para cada arquivo .txt do diretório, em ordem numérica de RecordID:
        ler cabeçalho Time,Parameter,Value
        observações = []
        para cada linha:
            tempo = converter HH:MM para minutos
            valor = converter Value para float;
                    se vazio ou valor == -1, descartar a célula
            se Parameter == "RecordID":
                se valor é válido: record_id = inteiro(valor)
                continuar
            se valor é válido:
                observações.adicionar(tempo, Parameter, valor)

        se RecordID possui desfecho no CSV:
            registros.adicionar(RecordID, observações, desfecho binário)
    retornar registros
```

O carregador preserva a ordem das linhas de cada arquivo. Essa ordem é relevante
 apenas para o desempate da última observação quando há dois registros com o mesmo
 tempo; a ordenação posterior dos históricos por `RecordID` só ocorre depois da
 amostragem dos blocos.

## 3. Formulação do problema

Considere um bloco finito de históricos $H_1,\ldots,H_n$, um alfabeto finito de estados observáveis $\mathcal V$ e um kernel de representação

$$
K_i(v)=\Pr(V=v\mid H_i),\qquad v\in\mathcal V.
$$

Um recuperador escolhe uma ação $a(v)\in[0,1]$ para cada estado. Para perda absoluta e escalas unitárias, o risco do histórico $i$ é

$$
L_i(a)=\sum_{v\in\mathcal V}K_i(v)|a(v)-g_i|.
$$

O risco minimax da família $B$ é

$$
R(B)=\inf_{a:\mathcal V\to[0,1]}\max_{i\in B}L_i(a).
$$

Definimos o maior risco pareado por

$$
R_2(B)=\max_{\{i,j\}\subseteq B}R(\{i,j\}).
$$

O excesso coletivo é certificado quando $R(B)>R_2(B)$. Como a implementação utiliza intervalos certificados, a decisão operacional é mais forte:

$$
\underline R(B)>\max_{\{i,j\}\subseteq B}\overline R(\{i,j\}),
$$

onde $\underline R$ e $\overline R$ são, respectivamente, os limites inferior e superior calculados pelo procedimento. Se o limite superior global não excede o maior limite inferior pareado, classifica-se o bloco como sem excesso coletivo certificado. Os casos intermediários permanecem inconclusivos.

Essa distinção evita confundir uma aproximação numérica ou uma desigualdade não identificada com uma certificação matemática.

### 3.1. Programa linear para alvos binários

Como o alvo é binário e as ações são restringidas a $[0,1]$, o valor absoluto pode
ser linearizado sem variável auxiliar por estado. Para um bloco $B$ com alfabeto
$\mathcal V_B=\{v_1,\ldots,v_m\}$, introduz-se uma variável $a_v$ para cada saída e
uma variável $t$ para o pior risco. O problema independente usado na confirmação é

$$
\begin{aligned}
\text{minimizar}\quad &t\\
\text{sujeito a}\quad
&\sum_{v\in\mathcal V_B}K_i(v)a_v-t\leq 0,
&& i\in B:g_i=0,\\
&-\sum_{v\in\mathcal V_B}K_i(v)a_v-t\leq -1,
&& i\in B:g_i=1,\\
&0\leq a_v\leq 1,
&&v\in\mathcal V_B,\\
&t\geq0.
\end{aligned}
$$

De fato, para $g_i=0$ vale $|a_v-g_i|=a_v$; para $g_i=1$ vale
$|a_v-g_i|=1-a_v$ e $\sum_vK_i(v)=1$. O valor ótimo de $t$ é $R(B)$. O mesmo
programa, restringindo $B$ a cada combinação de dois históricos, produz todos os
riscos pareados. Essa formulação é suficiente para reconstruir o verificador
independente com qualquer solucionador de programação linear que aceite restrições
de desigualdade e limites de caixa.

O solucionador principal trabalha com certificados racionais e pode devolver um
intervalo $[\underline R(B),\overline R(B)]$ quando a proposta numérica não foi
convertida em uma igualdade racional certificada. O verificador independente resolve
o LP em ponto flutuante com HiGHS e retorna um único valor; por isso, sua confirmação
é numérica e deve ser interpretada separadamente da certificação racional.

### 3.2. Regra formal de classificação

Para cada bloco, sejam

$$
U_2(B)=\max_{\{i,j\}\subseteq B}\overline R(\{i,j\}),
\qquad
L_2(B)=\max_{\{i,j\}\subseteq B}\underline R(\{i,j\}).
$$

O programa registra os dois pares testemunhas, um que maximiza $U_2$ e outro que
maximiza $L_2$. Define-se

$$
\Delta_-(B)=\underline R(B)-U_2(B),
\qquad
\Delta_+(B)=\overline R(B)-L_2(B).
$$

A classificação usada no arquivo de resultados é exatamente:

```text
se Δ_-(B) > 0:
    collective_excess_certified
senão se Δ_+(B) <= 0:
    no_collective_excess_certified
senão:
    inconclusive_between_bounds
```

O primeiro caso é uma prova por separação de intervalos: mesmo o menor risco global
certificado excede o maior risco pareado certificado. O segundo caso mostra que o
maior risco global permitido pelo intervalo não excede o maior risco pareado mínimo
certificado. O terceiro caso não autoriza conclusão. No LP independente, em que cada
risco é um ponto numérico, usa-se uma tolerância $10^{-10}$ apenas para tratar erro
de ponto flutuante; $\Delta>10^{-10}$ recebe a primeira classe e os demais casos a
segunda.

### 3.3. Escopo em relação ao teorema das estrelas

O cálculo empírico desta seção resolve o POM finito geral. Ele não usa a
caracterização específica de uma estrela heterogênea, não aplica o perfil exato de
estrelas e não constitui um teste empírico do teorema das estrelas. Para que essa
caracterização pudesse ser usada, seria necessário demonstrar, para cada instância,
as hipóteses estruturais correspondentes: uma saída central comum, saídas foliares
distintas, folhas determinísticas, pesos positivos e a forma de ação desacoplada.

Assim, há duas afirmações logicamente separadas. A primeira é matemática: sob as
hipóteses de uma estrela, o teorema fornece o perfil exato e as testemunhas. A
segunda é computacional: para os kernels construídos nos dados, o LP geral calcula
e verifica certificados de obstrução. A segunda não valida a primeira nos dados nem
mostra que registros clínicos reais formam estrelas. A conexão entre ambas permanece
uma redução condicional, que só poderia ser reivindicada depois de uma auditoria
estrutural adicional.

## 4. Protocolos de representação

Foram definidos dois protocolos.

### 4.1. Seleção uniforme de observações

No protocolo `uniform_observation`, cada observação válida da janela é convertida em um estado $(p,q)$, em que $p$ é o parâmetro e $q$ é o valor quantizado. Repetições contam como massa. Para o histórico $i$,

$$
K_i(p,q)=\frac{N_i(p,q)}{\sum_{p',q'}N_i(p',q')}.
$$

Assim, a representação seleciona uniformemente uma observação real do histórico dentro da janela. Os dados fornecem as observações que populam o suporte e as massas empíricas, mas a seleção uniforme é imposta pelo protocolo de auditoria; ela não é inferida como modelo de aquisição clínica. O mecanismo estocástico é, portanto, uma intervenção representacional definida neste estudo, não uma estimativa da distribuição natural de aquisição dos sinais.

### 4.2. Controle determinístico

No protocolo `last_observation`, seleciona-se a observação válida mais recente do histórico na mesma janela. O kernel é uma massa unitária no estado correspondente. Este controle testa se o excesso coletivo desaparece quando a representação deixa de ser estocástica; ele não pretende provar que o processo clínico subjacente seja determinístico ou aleatório.

### 4.3. Quantização

Os parâmetros e passos de quantização foram fixados da seguinte forma:

| Parâmetro | Passo |
|---|---:|
| `HR` | 5,0 |
| `NISysABP` | 10,0 |
| `RespRate` | 2,0 |
| `Temp` | 0,5 |
| `Creatinine` | 0,1 |
| `BUN` | 5,0 |
| `Urine` | 100,0 |

O conjunto principal usa esses sete parâmetros. As análises de sensibilidade usam a mesma quantização, uma janela de seis horas ou os subconjuntos de variáveis vitais e renais indicados adiante.

### 4.4. Construção determinística do kernel a partir de uma lista de observações

O kernel não é ajustado por máxima verossimilhança e não usa o desfecho para definir
as probabilidades. Dado um registro elegível, primeiro constrói-se a lista ordenada
de observações válidas na janela. No modo estocástico, cada ocorrência da lista gera
uma massa $1/N_i$, inclusive quando duas ocorrências têm o mesmo estado quantizado.
No modo determinístico, conserva-se apenas o estado da observação de maior tempo;
em empate de tempo, a primeira ocorrência da sequência do arquivo é preservada.

O procedimento equivalente é:

```text
CONSTRUIR_KERNEL(registros, modo, T, P, passos):
    listas = []
    registros_usáveis = []

    para cada registro r em registros:
        observações = [o em r.observações
                       se o.tempo < 60*T e o.parâmetro pertence a P]
        se observações estiver vazia:
            continuar

        se modo == "uniform_observation":
            estados = [ (o.parâmetro,
                         round_python(o.valor / passos[o.parâmetro]))
                        para o em observações ]
        senão se modo == "last_observation":
            o* = primeira observação que maximiza o.tempo
            estados = [ (o*.parâmetro,
                         round_python(o*.valor / passos[o*.parâmetro])) ]
        senão:
            erro

        listas.append(estados)
        registros_usáveis.append(r)

    V = ordenar_lexicograficamente(união de todas as listas)
    K = matriz com uma linha por lista e uma coluna por estado em V

    para cada linha i com lista estados:
        para cada v em V:
            K[i,v] = contagem(estados == v) / comprimento(estados)
        verificar soma(K[i,*]) == 1

    retornar K, V, registros_usáveis
```

Consequentemente, o número de estados do decodificador depende do bloco e do modo.
Esse número é registrado no resultado para permitir verificar que o mesmo alfabeto
foi reconstruído.

## 5. Procedimento computacional

Os históricos elegíveis foram organizados em blocos de oito por três esquemas declarados: amostragem aleatória simples, amostragem estratificada por desfecho e blocos estratificados disjuntos. A amostragem simples não reutiliza um registro dentro do mesmo bloco, mas permite reutilização entre blocos e pode produzir blocos homogêneos. A amostragem estratificada seleciona quatro registros de cada desfecho por bloco e permite reutilização entre blocos. A amostragem disjunta faz a mesma composição sem reutilizar registros. Em cada bloco, o kernel foi construído apenas a partir dos históricos daquele bloco. Para cada kernel, calcularam-se o risco global e todos os riscos pareados. O procedimento de recuperação utiliza aritmética racional para as frequências empíricas e retorna limites exatos ou intervalares, preservando a incerteza do solucionador quando não há igualdade certificada.

Uma regra histórica de seleção substituía o último registro de um bloco homogêneo pelo primeiro registro elegível de desfecho oposto. Essa regra não é usada como análise principal. Ela foi mantida como protocolo `legacy_balanced` apenas para reproduzir a execução anterior e medir o efeito da substituição: em 100 blocos, 30 receberam substituição, 800 posições corresponderam a 705 registros distintos e um registro apareceu em 30 blocos.

O resumo de cada bloco contém: identificadores dos históricos, prevalência do desfecho, número de estados do decodificador, risco global, maior risco pareado, pares testemunhas, diferença entre os limites relevantes e a classificação final. Nenhum caso inconclusivo foi convertido em positivo ou negativo.

A análise de 20 blocos usa blocos de oito e semente `20261210`. A análise de 100 blocos usa os mesmos critérios, com 100 blocos de oito. A sensibilidade utiliza 20 blocos por cenário e sementes deslocadas de forma determinística.

### 5.1. Elegibilidade e formação dos blocos

Os blocos são formados depois do filtro de janela e parâmetros, mas antes da
construção dos kernels. A amostragem é feita uma vez por bloco e os mesmos blocos
são usados nos dois modos de representação; assim, a comparação não mistura efeito
de representação com efeito de composição do conjunto.

O pseudocódigo abaixo explicita a semente, a reutilização e a regra de cada esquema.
`sample(A,k)` é amostragem sem reposição dentro de uma chamada, e `shuffle(A)` é o
embaralhamento do gerador pseudoaleatório local inicializado pela semente indicada.

```text
FORMAR_BLOCOS(registros, n_blocos, tamanho, semente, esquema):
    elegíveis = [r para r em registros se janela(r) não vazia]
    rng = Random(semente)
    zeros = [r em elegíveis se r.desfecho == 0]
    uns    = [r em elegíveis se r.desfecho == 1]
    blocos = []
    substituições = 0

    se esquema == "simple_random":
        repetir n_blocos vezes:
            blocos.adicionar(rng.sample(elegíveis, tamanho))

    se esquema == "stratified":
        n0 = tamanho // 2
        n1 = tamanho - n0
        repetir n_blocos vezes:
            blocos.adicionar(rng.sample(zeros, n0)
                             concatenado com rng.sample(uns, n1))

    se esquema == "disjoint_stratified":
        n0 = tamanho // 2
        n1 = tamanho - n0
        rng.shuffle(zeros); rng.shuffle(uns)
        exigir n_blocos <= min(len(zeros)//n0, len(uns)//n1)
        para b = 0,...,n_blocos-1:
            blocos.adicionar(zeros[b*n0:(b+1)*n0]
                             concatenado com uns[b*n1:(b+1)*n1])

    se esquema == "legacy_balanced":
        repetir n_blocos vezes:
            bloco = rng.sample(elegíveis, tamanho)
            se os desfechos em bloco forem todos iguais:
                r* = primeiro elegível com desfecho oposto
                bloco[-1] = r*
                substituições += 1
            blocos.adicionar(bloco)

    para cada bloco:
        ordenar bloco por RecordID crescente
    retornar blocos e metadados de reutilização/substituição
```

O esquema `legacy_balanced` é reproduzido somente para auditoria histórica. Ele não
é uma amostragem aleatória simples, porque altera a composição observada depois do
sorteio. Nos esquemas `simple_random` e `stratified`, um registro pode reaparecer em
blocos diferentes; no esquema `disjoint_stratified`, não pode.

### 5.2. Auditoria de um bloco

Para tornar explícita a ligação entre o kernel e as tabelas de resultados, o
procedimento de um bloco é:

```text
ANALISAR_BLOCO(bloco, modo, T, P, passos):
    K, V, registros_usáveis = CONSTRUIR_KERNEL(bloco, modo, T, P, passos)
    g = [r.desfecho para r em registros_usáveis]
    escalas = [1 para cada r em registros_usáveis]

    global = HYBRID_RECOVERY(K, g, escalas)
    pares = []
    para cada par (i,j) com i < j:
        pares.adicionar(HYBRID_RECOVERY([K[i],K[j]], [g[i],g[j]], [1,1]))

    par_superior = par com maior upper; desempatar por maior lower
    par_inferior = par com maior lower; desempatar por maior upper
    delta_inferior = global.lower - par_superior.upper
    delta_superior = global.upper - par_inferior.lower

    se delta_inferior > 0:
        status = "collective_excess_certified"
    senão se delta_superior <= 0:
        status = "no_collective_excess_certified"
    senão:
        status = "inconclusive_between_bounds"

    retornar riscos, pares testemunhas, deltas, status e metadados do bloco
```

`HYBRID_RECOVERY` é a única fronteira entre a auditoria de dados e o solucionador
principal. Ele recebe uma matriz de probabilidades por linha, os alvos e as escalas,
e deve retornar pelo menos `lower`, `upper`, `gap`, `optimal` e um método. O contrato
matemático é que $[\texttt{lower},\texttt{upper}]$ contenha o risco minimax da
família; quando `gap=0`, o valor é certificado como exato pelo verificador racional.
O verificador independente substitui essa fronteira pelo LP da Seção 3.1 e, por
isso, pode ser implementado sem o módulo do solucionador principal.

### 5.3. Execução das análises

O procedimento completo para um cenário é:

```text
EXECUTAR(registros, n_blocos, tamanho, semente, T, P, passos, esquema):
    blocos = FORMAR_BLOCOS(registros, n_blocos, tamanho,
                           semente, esquema)
    para modo em ["uniform_observation", "last_observation"]:
        linhas[modo] = []
        para bloco em blocos:
            linhas[modo].adicionar(
                ANALISAR_BLOCO(bloco, modo, T, P, passos))
    para modo:
        resumo[modo] = contagem de cada status,
                       fração de gaps globais nulos,
                       mediana/média/mínimo/máximo de delta_inferior
    retornar protocolo, linhas e resumos
```

Na execução com `--compare-sampling`, `EXECUTAR` é chamado com os mesmos argumentos
para `simple_random`, `stratified` e `disjoint_stratified`. O resultado principal
continua sendo o esquema passado em `--sampling-scheme`. Na análise de sensibilidade,
os cenários são percorridos nesta ordem fixa:

| Ordem | Nome | Janela | Parâmetros |
|---:|---|---:|---|
| 0 | `base_24h` | 24 h | sete parâmetros |
| 1 | `base_6h` | 6 h | sete parâmetros |
| 2 | `vitals_24h` | 24 h | `HR`, `NISysABP`, `RespRate`, `Temp` |
| 3 | `renal_24h` | 24 h | `Creatinine`, `BUN`, `Urine` |

O cenário de ordem $k$ recebe a semente `20261210 + k`. Essa regra é deliberada:
ela evita que a sensibilidade seja confundida com uma repetição idêntica do mesmo
sorteio, mas não constitui uma análise estatística de incerteza sobre a população.

### 5.4. Teste de permutação dos desfechos

Para avaliar se o excesso observado é específico da associação entre os kernels e o
desfecho, mantiveram-se os mesmos blocos e os mesmos kernels e permutaram-se apenas
os rótulos dentro de cada bloco. A permutação preserva o número de rótulos $1$ em
cada bloco; a atribuição observada é retirada da distribuição nula. Para oito
históricos com quatro rótulos de cada classe, há
${8\choose4}-1=69$ atribuições nulas distintas. A análise principal avaliou todas
essas atribuições em cada um dos 20 blocos estratificados.

O kernel não depende do rótulo: ele é construído somente a partir dos históricos,
da janela, dos parâmetros e da quantização. Assim, a permutação altera apenas o
vetor de alvos recebido pelo recuperador. Para cada atribuição, calculou-se a mesma
estatística conservadora

$$
\Delta_-=\underline R(B)-\max_{\{i,j\}\subseteq B}\overline R(\{i,j\}).
$$

O p-valor unilateral descritivo por bloco é

$$
p_B=\frac{1+\#\{\Delta_-^{\mathrm{perm}}\geq\Delta_-^{\mathrm{obs}}\}}
{1+m_B},
$$

onde $m_B$ é o número de atribuições nulas avaliadas. O termo $1$ evita p-valor
nulo e corresponde à convenção de incluir uma cópia conservadora da atribuição
observada. O resultado agregado reporta a mediana dos p-valores, as medianas de
$\Delta_-$ observado e nulo e a fração de blocos em que o valor observado excede a
mediana nula. Esses resumos são descritivos: os blocos podem compartilhar registros
em esquemas com reutilização e não se faz uma inferência populacional ou causal.

```text
TESTE_PERMUTACAO(blocos, modo, n_permutacoes, semente):
    para cada bloco B:
        K = CONSTRUIR_KERNEL(B, modo)       # fixo para todas as atribuições
        g_obs = [r.desfecho para r em B]
        obs = ANALISAR_COM_KERNEL(K, g_obs)
        nulas = todas as atribuições binárias distintas com soma(g) = soma(g_obs)
        remover g_obs de nulas
        se n_permutacoes for menor que |nulas|:
            selecionar n_permutacoes com Random(semente + 1)
        para g_perm em nulas:
            resultado = ANALISAR_COM_KERNEL(K, g_perm)
            guardar resultado.delta_lower_exact e resultado.status
        p_B = (1 + contar(delta_perm >= obs.delta_lower)) / (1 + número de nulas)
    retornar linhas observadas, linhas nulas, p_B e resumos
```

## 6. Resultados principais

Os resultados dos 20 blocos com amostragem estratificada são:

| Protocolo | Blocos | Excesso coletivo certificado | Sem excesso certificado | Inconclusivos | Fração com intervalo global degenerado | Mediana de $\Delta_-$ |
|---|---:|---:|---:|---:|---:|---:|
| Seleção uniforme | 20 | 20 | 0 | 0 | 0,100 | 0,0514864 |
| Última observação | 20 | 0 | 20 | 0 | 1,000 | 0 |

Aqui $\Delta_-$ é o limite inferior do risco global menos o maior limite superior pareado. Para a seleção uniforme estratificada, a fração de certificados coletivos foi 1,00; para o controle determinístico, foi 0.

Na execução ampliada de 100 blocos, a seleção uniforme estratificada produziu 99 certificados coletivos, um bloco sem excesso certificado e nenhum inconclusivo. A amostragem aleatória simples produziu 69 certificados e 31 blocos sem excesso; a amostragem estratificada disjunta produziu 100 certificados. A última observação produziu zero certificados coletivos nos 100 blocos em todos os esquemas.

| Esquema de blocos | Registros distintos | Blocos homogêneos | Excesso coletivo certificado | Sem excesso | Inconclusivos |
|---|---:|---:|---:|---:|---:|
| Aleatório simples | 731 | 30 | 69 | 31 | 0 |
| Estratificado | 658 | 0 | 99 | 1 | 0 |
| Estratificado disjunto | 800 | 0 | 100 | 0 | 0 |
| Regra histórica com substituição | 705 | 0 | 99 | 1 | 0 |

As contagens mostram por que a frequência de certificados não deve ser reportada sem o esquema de seleção. A regra histórica com substituição não é equivalente à amostragem aleatória simples: ela elimina blocos homogêneos por construção e reutiliza um participante específico em até 30 blocos. Com oito históricos por bloco e muitos estados possíveis, a combinação de randomização imposta e suportes sobrepostos torna plausível uma frequência alta de separações coletivas; portanto, 99/100 não deve ser tratado como uma prevalência natural nem como o principal resultado científico. O resultado principal é que existem certificados estritos, reproduzíveis e verificáveis sob o protocolo declarado, enquanto o controle determinístico não os produz.

### 6.1. Especificidade em relação ao desfecho

No teste exato de permutação dos 20 blocos principais, cada bloco tinha quatro
históricos de cada classe e foram avaliadas as 69 atribuições nulas distintas,
totalizando 1.380 atribuições. Os kernels e os históricos permaneceram inalterados;
somente os desfechos foram permutados.

| Representação | Certificados observados | Certificados nas permutações | Mediana de $\Delta_-$ observada | Mediana nula | Mediana de $p_B$ | Observado acima da mediana nula |
|---|---:|---:|---:|---:|---:|---:|
| Seleção uniforme | 20/20 | 1.372/1.380 | 0,0514864 | 0,0543077 | 0,671429 | 7/20 |

O resultado é negativo para a hipótese de especificidade do certificado em relação
ao desfecho neste protocolo: a estatística observada não foi maior que a distribuição
nula. Isso não prova que o desfecho seja irrelevante em geral. Mostra apenas que,
mantendo os kernels fixos e condicionando ao número de rótulos por bloco, a geometria
dos suportes é suficiente para produzir quase a mesma frequência de certificados.
Consequentemente, a frequência 20/20 ou 99/100 não pode ser usada como evidência de
que a obstrução detecta estrutura clínica do alvo. O teste informa uma limitação
substantiva da interpretação empírica e orienta a próxima comparação com
representações e alvos pré-especificados.

## 7. Análise de sensibilidade

Foram avaliados quatro cenários com 20 blocos:

| Cenário | Protocolo | Positivos | Sem excesso | Inconclusivos | Mediana de $\Delta_-$ |
|---|---|---:|---:|---:|---:|
| base 24 h | Seleção uniforme | 20 | 0 | 0 | 0,0514864 |
| base 24 h | Última observação | 0 | 20 | 0 | 0 |
| base 6 h | Seleção uniforme | 19 | 1 | 0 | 0,0521105 |
| base 6 h | Última observação | 0 | 20 | 0 | 0 |
| vitais, 24 h | Seleção uniforme | 20 | 0 | 0 | 0,0511274 |
| vitais, 24 h | Última observação | 0 | 20 | 0 | 0 |
| renais, 24 h | Seleção uniforme | 19 | 1 | 0 | 0,0297473 |
| renais, 24 h | Última observação | 0 | 20 | 0 | 0 |

Os resultados permanecem positivos sob as quatro configurações estocásticas, embora a frequência diminua no subconjunto renal. O controle determinístico permanece sem excesso coletivo certificado em todos os cenários. A sensibilidade usa amostragem estratificada, sem a regra histórica de substituição.

## 8. Interpretação

O contraste entre os protocolos é compatível com a seguinte interpretação restrita: a seleção estocástica de estados observados pode produzir uma incompatibilidade coletiva entre históricos que não aparece sob a escolha determinística da última observação. Esse padrão é esperado como possibilidade quando um protocolo randomiza a saída e os suportes dos históricos se sobrepõem. O resultado é uma propriedade da representação construída, do alvo de mortalidade hospitalar e da composição dos blocos analisados, não uma propriedade isolada dos dados brutos.

Não se pode concluir que:

- o processo clínico subjacente seja aleatório;
- a seleção uniforme seja uma lei de aquisição dos sinais;
- a mortalidade seja recuperável ou irrecuperável em qualquer outra representação;
- o POM melhore decisões, prognóstico ou atendimento;
- os resultados se generalizem automaticamente para outras bases, hospitais ou populações.

O controle determinístico é importante porque exclui, neste protocolo, a explicação de que qualquer incompatibilidade entre históricos seja automaticamente uma obstrução coletiva. Ele mostra que a obstrução observada depende da estocasticidade introduzida pelo protocolo, mas não identifica uma lei clínica de aleatoriedade. Ainda assim, o controle não elimina todos os possíveis vieses de seleção, quantização ou composição dos blocos.

## 9. Reprodutibilidade e proveniência

Os artefatos computacionais incluem o carregador do formato do desafio, a construção dos kernels, a rotina de certificação, o verificador independente por programação linear, os testes unitários e os arquivos JSON e CSV por bloco. Os arquivos de entrada utilizados nesta execução foram registrados pelos seguintes hashes SHA-256:

| Arquivo | SHA-256 |
|---|---|
| `set-a.zip` | `1433638192fda622e8bb11a4559b8af2dbb1c69f0e1c3b5b606cc12aabd0a4c5` |
| `Outcomes-a.txt` | `2613ea60ccda29f87571a7d6b09ad130858a8ccd66325bd073365925026883c2` |

Uma execução equivalente, depois de disponibilizar os arquivos localmente, é:

```bash
python3 physionet2012/main.py \
  --data-root physionet2012/data/set-a \
  --outcomes physionet2012/data/Outcomes-a.txt \
  --output-root physionet2012/results_sampling_20 \
  --blocks 20 \
  --block-size 8 \
  --seed 20261210 \
  --sampling-scheme stratified \
  --compare-sampling \
  --sensitivity-blocks 20
```

Os testes podem ser executados com:

```bash
python3 -m unittest discover -s physionet2012/tests -q
```

A verificação independente dos 100 blocos do protocolo histórico é executada com:

```bash
python3 physionet2012/independent_lp.py \
  --data-root physionet2012/data/set-a \
  --outcomes physionet2012/data/Outcomes-a.txt \
  --output physionet2012/results_independent_legacy.json \
  --blocks 100 \
  --block-size 8 \
  --seed 20261210 \
  --sampling-scheme legacy_balanced \
  --reference-results physionet2012/results_legacy/results.json
```

Sem importar o solucionador da auditoria principal, HiGHS reproduziu 99/100
certificados no protocolo estocástico e 0/100 no controle determinístico. A maior
diferença no risco global foi $3,33\times10^{-16}$, sem divergência de classificação;
os hashes dos dois arquivos de entrada coincidiram.

A execução principal requer o módulo `codigo/EMAR_SB_v4.py`, além das dependências
do repositório e dos dados locais. O verificador independente não importa esse
módulo: resolve o problema diretamente com `scipy.optimize.linprog` e HiGHS. Assim,
se a distribuição do solucionador principal estiver incompleta, a confirmação
numérica independente continua reproduzível. O código não baixa dados
automaticamente e não inclui credenciais ou dados fora do conjunto público utilizado.

### 9.1. Contrato dos arquivos de saída

O arquivo `results.json` contém quatro camadas. A primeira identifica o conjunto e o
alvo. A segunda, `protocol`, registra janela, parâmetros, quantização, semente,
esquema de amostragem, tamanho e número de blocos, número de posições, registros
distintos, reutilização, blocos homogêneos e substituições. A terceira, `modes`,
contém uma entrada para cada modo de representação. Cada modo possui `summary` e
`blocks`. A quarta, quando solicitada, contém `sampling_comparison`, `sensitivity` e
`provenance`.

Um registro de bloco tem a seguinte semântica:

| Campo | Conteúdo |
|---|---|
| `record_ids` | IDs ordenados dos históricos usados |
| `outcomes` | sequência de alvos binários na mesma ordem |
| `decoder_state_count` | $|\mathcal V_B|$ |
| `global` | limites e método do risco global |
| `pair_max_upper` | maior limite superior pareado e seu par |
| `pair_max_lower` | maior limite inferior pareado e seu par |
| `delta_lower_exact` | $\Delta_-$ como fração textual |
| `delta_upper_exact` | $\Delta_+$ como fração textual |
| `collective_status` | uma das três classes formais |

Os campos com sufixo `_exact` são serializados como texto porque uma fração racional
pode não caber exatamente em um número JSON de ponto flutuante. Os campos `lower` e
`upper` paralelos são conveniências numéricas para tabelas e gráficos; não substituem
as frações textuais na auditoria.

O arquivo `blocks.csv` achata uma linha por bloco e modo. Suas colunas são
`mode`, `block`, `collective_status`, `global_lower`, `global_upper`, `pair_upper`,
`delta_lower`, `delta_upper`, `state_count` e `record_ids`, nesta ordem lógica. O
arquivo `sensitivity.csv` tem uma linha por cenário e modo, com as contagens de
status, a fração de certificados, a mediana de $\Delta_-$ e a fração de riscos
globais degenerados.

Quando o teste de permutação é solicitado, `results.json` acrescenta
`permutation_test`. Para cada modo, `observed` e `null` resumem as atribuições
observadas e permutadas; `block_summaries` contém a mediana nula, o posto observado
e o p-valor unilateral de cada bloco; `observed_rows` e `null_rows` preservam os
valores exatos de $\Delta_-$. Os arquivos
`permutation_<mode>_observed.csv`, `permutation_<mode>_null.csv` e
`permutation_<mode>_blocks.csv` são exportados para auditoria tabular. As
permutações nulas mantêm a soma dos desfechos em cada bloco e excluem a atribuição
observada.

O resumo por modo é calculado sem arredondar as frações de decisão:

```text
RESUMIR(linhas):
    contagens = contar collective_excess_certified,
                       no_collective_excess_certified,
                       inconclusive_between_bounds
    exatamente_classificadas = linhas sem status inconclusivo
    gaps_nulos = linhas cujo global.gap_exact == "0"
    deltas = converter delta_lower_exact de texto para Fraction
    retornar número de blocos, contagens,
             fração de certificados,
             fração exatamente classificada,
             fração de gaps nulos,
             mediana, média, mínimo e máximo de deltas
```

Os valores decimais exibidos no relatório são apenas formatação dos valores
persistidos; a comparação de status ocorre antes dessa formatação.

### 9.2. Pseudocódigo do verificador independente

O verificador por programação linear é reconstruível diretamente a partir da
formulação da Seção 3.1. Ele não importa `EMAR_SB_v4`; usa o mesmo carregador, a
mesma quantização e os mesmos blocos, mas resolve cada família de forma independente:

```text
LP_RISCO(K, g):
    m = número de colunas de K
    variáveis = a[0..m-1] e t
    objetivo = vetor [0,...,0,1]
    restrições = []

    para cada linha K_i e alvo g_i:
        se g_i == 0:
            adicionar (K_i[0],...,K_i[m-1], -1) <= 0
        se g_i == 1:
            adicionar (-K_i[0],...,-K_i[m-1], -1) <= -1

    limites de a[v] = [0,1]; limite de t = [0,+infinito)
    solução = LINPROG(objetivo, restrições, limites, método="HiGHS")
    exigir solução bem-sucedida
    retornar solução.valor_objetivo

VERIFICAR_INDEPENDENTE(registros, semente, esquema):
    elegíveis = filtrar registros por janela de 24 h e parâmetros padrão
    blocos = FORMAR_BLOCOS(elegíveis, 100, 8, semente, esquema)
    para cada bloco:
        para modo em [uniform_observation, last_observation]:
            K = CONSTRUIR_KERNEL(bloco, modo, 24 h, parâmetros padrão, passos)
            global = LP_RISCO(K, alvos(bloco))
            pares = [LP_RISCO(K[[i,j]], [g_i,g_j]) para i<j]
            delta = global - máximo(pares)
            status = collective_excess_certified se delta > 1e-10;
                     no_collective_excess_certified caso contrário
    retornar todas as linhas, medianas e contagens
```

Quando recebe `--reference-results`, o verificador também lê o JSON persistido do
solucionador principal e compara, bloco a bloco, o risco global, o maior risco
pareado, $\Delta_-$ e a classe. Essa comparação não executa novamente o solucionador
principal; ela apenas mede a diferença entre duas saídas já calculadas.

### 9.3. Interface de linha de comando

A interface do programa principal é determinada pelos seguintes argumentos:

| Argumento | Obrigatório | Padrão | Função |
|---|---:|---|---|
| `--data-root` | sim | — | diretório dos registros `.txt` |
| `--outcomes` | sim | — | arquivo de desfechos |
| `--output-root` | não | `physionet2012/results` | diretório dos resultados |
| `--blocks` | não | 20 | número de blocos |
| `--block-size` | não | 8 | históricos por bloco |
| `--seed` | não | 20261210 | semente do esquema principal |
| `--input-hours` | não | 24,0 | horizonte em horas |
| `--sampling-scheme` | não | `stratified` | desenho dos blocos |
| `--compare-sampling` | não | falso | executa os três desenhos não legados |
| `--sensitivity-blocks` | não | 0 | se positivo, executa os quatro cenários de sensibilidade |
| `--permutation-blocks` | não | 0 | se positivo, executa o teste de permutação nesses blocos |
| `--permutation-count` | não | todas | limita o número de atribuições nulas distintas por bloco |
| `--permutation-mode` | não | `uniform_observation` | representação: estocástica, determinística ou `both` |

O programa calcula os hashes de `Outcomes-a.txt` e, quando presente no diretório
parente dos registros, de `set-a.zip`. O relatório Markdown é salvo em
`<output-root>/relatorio_empirico.md`; portanto, duas execuções com diretórios de
saída diferentes não sobrescrevem o relatório uma da outra.

A execução da análise apresentada neste artigo é:

```bash
python3 physionet2012/main.py \
  --data-root physionet2012/data/set-a \
  --outcomes physionet2012/data/Outcomes-a.txt \
  --output-root physionet2012/results_permutation_20_exact \
  --blocks 20 --block-size 8 --seed 20261210 \
  --sampling-scheme stratified \
  --permutation-blocks 20 \
  --permutation-mode uniform_observation
```

## 10. Limitações

Primeiro, a análise utiliza apenas o conjunto A e um desfecho binário. Segundo, o particionamento em blocos de oito fornece certificados locais, não uma estimativa populacional. Terceiro, a frequência de certificados depende do esquema de amostragem; a regra histórica de substituição introduzia reutilização e não deve ser tratada como amostragem aleatória. Quarto, o kernel estocástico é uma escolha de auditoria baseada em seleção uniforme de observações reais; não foi ajustado como modelo clínico. Quinto, os estados dependem da quantização declarada. Sexto, a frequência alta de certificados não pode ser interpretada como prevalência de um fenômeno natural: oito históricos por bloco, muitos estados e suportes sobrepostos tornam plausível a separação sob randomização imposta. Sétimo, o teste de permutação é condicional aos mesmos kernels, blocos e contagens de desfechos; seu resultado negativo para especificidade não exclui associações sob outros desenhos. Oitavo, a análise não inclui validação externa, teste prospectivo, comparação com decisões clínicas ou avaliação de utilidade.

Além disso, não se impõe uma redução para estrelas heterogêneas. Os resultados foram calculados no POM finito geral e não testam o teorema das estrelas. Portanto, não se pode transferir diretamente para os dados qualquer teorema específico de estrelas sem verificar suas hipóteses, como uma saída central comum, saídas foliares distintas e ausência de acoplamento entre ações.

Finalmente, o fato de a maioria dos blocos ter certificado positivo não demonstra estabilidade sob todas as partições possíveis. A confirmação adequada deve variar sementes, blocos, janelas, quantização, parâmetros e critérios de inclusão, mantendo o protocolo definido antes de examinar os resultados.

## 11. Conclusão

Foi possível calcular certificados de obstrução coletiva em dados longitudinais reais do PhysioNet/CinC Challenge 2012 usando uma representação estocástica explicitamente definida e um controle determinístico. Com amostragem estratificada, 20 de 20 blocos apresentaram excesso coletivo certificado na configuração principal; em 100 blocos, foram 99/100. A comparação mostrou 69/100 na amostragem simples e 100/100 na amostragem estratificada disjunta. Essas contagens são descritores de protocolos fixos, não estimativas de prevalência natural; a existência de certificados racionais e sua verificação independente são a evidência central. A verificação independente por programação linear reproduziu as classificações do protocolo histórico sem divergência, com erro numérico máximo da ordem de $10^{-16}$.

O resultado estabelece uma validação computacional do procedimento geral em uma base real, mas não uma validação clínica nem um teste do teorema das estrelas. A permutação condicional mostra adicionalmente que, no desenho avaliado, a frequência de certificados não é específica dos desfechos observados: 1.372 de 1.380 atribuições nulas também foram certificadas e a mediana de $\Delta_-$ nula superou a observada. A conclusão defensável é condicional: sob o alvo, a janela, a quantização, o esquema de seleção e o mecanismo de representação declarados, a representação estocástica apresenta obstruções coletivas certificáveis no POM finito geral, mas o certificado não deve ser interpretado como evidência de estrutura clínica sem comparações adicionais. Não há, portanto, uma cadeia empírica de ponta a ponta entre os dados, uma redução a estrela e o teorema. A próxima etapa científica é testar a estabilidade fora da amostra, auditar as hipóteses estruturais de qualquer redução, comparar representações convencionais e avaliar se a auditoria orienta alguma intervenção de representação com benefício mensurável e clinicamente relevante.

## Referência

PHYSIONET. *Predicting Mortality of ICU Patients: The PhysioNet/Computing in Cardiology Challenge 2012*. Disponível em: <https://www.physionet.org/content/challenge-2012/1.0.0/>.
