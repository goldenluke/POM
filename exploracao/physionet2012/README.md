# Validação empírica multicoorte do POM

Este subprojeto executa a mesma auditoria finita em seis esquemas de dados:

- PhysioNet/Computing in Cardiology Challenge 2009, segmentos numéricos pré-T0;
- PhysioNet/CinC Challenge 2012, conjuntos A, B e C;
- PhysioNet/Computing in Cardiology Challenge 2015, alarmes arrítmicos adjudicados;
- PhysioNet/Computing in Cardiology Challenge 2019, conjuntos hospitalares A e B;
- MIMIC-IV Clinical Database Demo;
- eICU Collaborative Research Database Demo.

Os adaptadores convertem cada fonte para o contrato comum `ChallengeRecord`, com
um relógio relativo declarado — entrada na UTI, T0 ou disparo do alarme —, alvo
binário declarado e identificador opcional de centro. Challenge 2009 usa ocorrência oficial de episódio hipotensivo
agudo na janela de previsão; Challenge 2015 usa alarme verdadeiro/falso adjudicado;
Challenge 2012, MIMIC-IV e eICU usam mortalidade hospitalar. Challenge 2019 usa
ocorrência futura de `SepsisLabel` após uma janela inicial de 24 horas sem rótulo
positivo. Os conjuntos completos MIMIC-IV e eICU não são
distribuídos neste repositório; exigem credenciamento individual, treinamento e
aceite do acordo de uso do PhysioNet.

## Protocolo

Os alvos são binários e registrados na proveniência. As coortes de mortalidade e
sepse usam as primeiras 24 horas. Challenge 2009 usa as dez horas imediatamente
anteriores a T0, agregadas pela mediana de cada minuto; Challenge 2015 usa os cinco
minutos pré-alarme, agregados pela mediana de cada segundo. Sensibilidades com
janelas menores preservam o sufixo mais recente nesses dois protocolos. No
Challenge 2019, registros positivos dentro da janela inicial são excluídos e
o alvo consulta apenas linhas posteriores; medições posteriores nunca entram no
kernel. O relógio é `ICULOS-1`, e não a posição física da linha. O `SepsisLabel`
oficial é antecipado em seis horas em relação ao marco de sepse; logo, o alvo aqui
é explicitamente o rótulo fornecido após o marco, não uma reestimativa do início
clínico. O kernel `uniform_observation` atribui a cada histórico a frequência empírica
dos estados `(parâmetro, valor quantizado)` observados na janela e interpreta a
representação como a seleção uniforme de uma observação real. O kernel
`last_observation` seleciona a observação mais recente e funciona como controle
determinístico. Cada adaptador aplica a convenção de ausência de sua fonte. Em
particular, `-1` no Challenge 2012 e o código digital `-32768` nos sinais WFDB de
2009 são excluídos; nenhum deles é convertido em zero.

O POM é calculado em blocos reprodutíveis de oito históricos. Há três esquemas
explícitos: `simple_random` (aleatório simples, com possível reutilização entre
blocos), `stratified` (quatro registros de cada desfecho por bloco) e
`disjoint_stratified` (mesma composição, sem reutilização). O esquema
`legacy_balanced` reproduz a regra histórica de substituição de um registro em
blocos homogêneos e existe apenas para auditoria; não deve ser usado como análise
principal. Para cada bloco são comparados o risco global, o maior risco pareado e os
intervalos de certificação. A classificação `collective_excess_certified` só é
emitida quando o limite inferior do risco global excede o limite superior de todos
os pares. Resultados inconclusivos não são convertidos em confirmação.

Este protocolo usa dados reais, mas o mecanismo de seleção uniforme é uma
representação estocástica definida para a auditoria; não é uma estimativa da
aleatoriedade clínica ou do processo de aquisição. A análise por blocos também não é
uma estimativa populacional nem demonstra utilidade clínica.

As instâncias empíricas são problemas finitos gerais resolvidos por programação
linear. A topologia de estrela não é imposta aos dados, e o perfil analítico de
estrelas heterogêneas não é usado nem testado por estas execuções.

No caso binário, a auditoria também verifica a forma dual geométrica
`max_pi sum_v min(P_pi(v), Q_pi(v))`, equivalente a
`(1 - min_pi ||P_pi-Q_pi||_1)/2`. A complementação global dos rótulos é tratada
por uma única representante canônica: em blocos balanceados de oito registros, as
70 atribuições formam 35 pares complementares com risco e excesso exatamente
iguais nos artefatos.

O teste por bloco registra ainda `E_POM`, diferença entre o excesso observado e a
média nula, `Z_POM` quando o desvio-padrão nulo é positivo, e p-valores superior,
inferior e bilateral. A simetria por complementação limita o menor p-valor
unilateral a `2/70` e o bilateral por caudas duplicadas a `4/70`. Esses resumos são
condicionais ao bloco. Para evitar tratar
a mediana dos p-valores como um teste global, `--aggregate-permutation-blocks`
constrói blocos estratificados sem reutilização e compara a média de `delta_lower`
com uma permutação conjunta. A enumeração é exata quando o espaço conjunto cabe no
limite declarado e, nos demais casos, usa sorteios reprodutíveis. Cada excesso de
bloco é preservado como fração exata. Na enumeração, as comparações de cauda também
são racionais; médias, momentos e comparações de Monte Carlo usam ponto flutuante
IEEE 754 de 64 bits. O contrato numérico é registrado no artefato.

## Execução

Baixe o conjunto A e `Outcomes-a.txt` conforme as instruções do PhysioNet. Por
exemplo, depois de descompactar os arquivos em `dados/set-a`:

```bash
python3 physionet2012/main.py \
  --input-format challenge2012 \
  --data-root dados/set-a \
  --outcomes dados/Outcomes-a.txt \
  --blocks 20 \
  --block-size 8 \
  --sampling-scheme stratified \
  --compare-sampling
```

Os conjuntos B e C usam o mesmo comando, alterando `set-a` e `Outcomes-a.txt` para
os arquivos correspondentes. Os arquivos atualmente públicos do conjunto C foram
executados como segunda validação externa.

Os segmentos numéricos públicos do Challenge 2009 podem ser baixados sem
credenciais. O utilitário transfere apenas os 50 segmentos `b` que terminam em T0,
os cabeçalhos e os rótulos oficiais, sem os sinais de alta frequência:

```bash
python3 physionet2012/download_physionet2009.py

python3 physionet2012/main.py \
  --input-format challenge2009 \
  --data-root physionet2009/data/numerics_b \
  --input-hours 10 \
  --output-root physionet2012/results_challenge2009_100 \
  --blocks 100 --block-size 8 --seed 20261210 \
  --sampling-scheme stratified --compare-sampling \
  --sensitivity-blocks 20 --permutation-blocks 20
```

Para o Challenge 2015, o downloader enumera os 750 cabeçalhos públicos e seleciona
sem reposição até 20 registros em cada estrato tipo-de-alarme×rótulo, com semente
fixa. Estratos com menos de 20 registros entram integralmente. A seleção precede o
cálculo dos kernels e gera um manifesto com hashes:

```bash
python3 physionet2012/download_physionet2015.py

python3 physionet2012/main.py \
  --input-format challenge2015 \
  --data-root physionet2015/data/selected \
  --input-hours 0.08333333333333333 \
  --output-root physionet2012/results_challenge2015_100 \
  --blocks 100 --block-size 8 --seed 20261210 \
  --sampling-scheme stratified --compare-sampling \
  --sensitivity-blocks 20 --permutation-blocks 20
```

Os conjuntos A e B do Challenge 2019 são públicos e podem ser obtidos sem
credenciais. O utilitário abaixo enumera os objetos oficiais, verifica tamanho e
ETag, preserva arquivos completos já presentes e grava um manifesto de inventário:

```bash
python3 physionet2012/download_physionet2019.py \
  --root physionet2019/data --sets A B --workers 32
```

Uma execução prospectiva por conjunto usa:

```bash
python3 physionet2012/main.py \
  --input-format challenge2019 \
  --data-root physionet2019/data/training_setA \
  --output-root physionet2012/results_challenge2019_a_100 \
  --blocks 100 --block-size 8 --seed 20261210 \
  --sampling-scheme stratified --compare-sampling \
  --sensitivity-blocks 20 --permutation-blocks 20
```

O mesmo comando com `training_setB` fornece uma replicação entre sistemas
hospitalares. O alvo usado aqui é derivado para esta auditoria e não reproduz a
função utilidade oficial da competição de sepse.

Para o MIMIC-IV Demo:

```bash
python3 physionet2012/main.py \
  --input-format mimic_iv \
  --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2 \
  --output-root physionet2012/results_mimic_demo_20 \
  --blocks 20 --block-size 8 --sampling-scheme stratified \
  --sensitivity-blocks 20
```

Para o eICU Demo e a replicação por centro:

```bash
python3 physionet2012/main.py \
  --input-format eicu \
  --data-root eicu_demo/eicu-crd-demo-2.0.1 \
  --output-root physionet2012/results_eicu_demo_sites \
  --blocks 1 --block-size 4 --sampling-scheme stratified \
  --site-blocks 10
```

Após obter acesso individual às bases completas, os mesmos adaptadores aceitam a
estrutura oficial de diretórios. Para limitar memória, `--adapter-record-limit`
faz uma amostra uniforme reprodutível das primeiras estadas elegíveis antes de ler
as tabelas de eventos; a seleção não usa o valor do desfecho e a semente é a mesma
de `--seed`. O total anterior ao limite e o subconjunto efetivo ficam registrados
na proveniência. Exemplo:

```bash
python3 physionet2012/main.py \
  --input-format mimic_iv \
  --data-root dados/mimic-iv-3.1 \
  --dataset-name "MIMIC-IV 3.1 — amostra externa pré-especificada" \
  --adapter-record-limit 10000 \
  --output-root physionet2012/results_mimic_iv_3_1 \
  --blocks 100 --block-size 8 --seed 20261210 \
  --sampling-scheme stratified --compare-sampling \
  --sensitivity-blocks 20 --permutation-blocks 20
```

Para uma análise censitária ou por centro no eICU completo, omita o limite se houver
memória suficiente. Um limite pequeno pode retirar centros e não deve ser usado para
inferir cobertura hospitalar.

```bash
python3 physionet2012/main.py \
  --input-format eicu \
  --data-root dados/eicu-crd-2.0 \
  --dataset-name "eICU Collaborative Research Database 2.0" \
  --output-root physionet2012/results_eicu_2_0_sites \
  --blocks 100 --block-size 4 --seed 20261210 \
  --sampling-scheme stratified --site-blocks 10 \
  --permutation-blocks 20
```

O teste de especificidade mantém blocos e kernels fixos e enumera as permutações
distintas dos desfechos:

```bash
python3 physionet2012/main.py \
  --input-format challenge2012 \
  --data-root dados/set-b --outcomes dados/Outcomes-b.txt \
  --output-root physionet2012/results_set_b_permutation_20_exact \
  --blocks 20 --block-size 8 --sampling-scheme stratified \
  --permutation-blocks 20 --permutation-mode uniform_observation
```

O teste agregado em até 20 blocos disjuntos é executado por:

```bash
python3 physionet2012/main.py \
  --input-format challenge2012 \
  --data-root dados/set-b --outcomes dados/Outcomes-b.txt \
  --output-root physionet2012/results_set_b_aggregate \
  --blocks 1 --block-size 8 --sampling-scheme stratified \
  --aggregate-permutation-blocks 20 \
  --aggregate-permutation-draws 10000 \
  --aggregate-exact-limit 100000
```

Saídas:

- `results/results.json`: protocolo, resultados por bloco e resumos;
- `results/blocks.csv`: tabela compacta para inspeção e gráficos.

Verificação local:

```bash
python3 -m unittest discover -s physionet2012/tests -v
```

Verificação independente por programação linear, sem importar o solucionador da
auditoria principal:

```bash
python3 physionet2012/independent_lp.py \
  --data-root dados/set-a \
  --outcomes dados/Outcomes-a.txt \
  --output results/independent.json \
  --blocks 100 \
  --block-size 8 \
  --sampling-scheme legacy_balanced \
  --reference-results results/results.json
```

Para Challenge 2019, o mesmo verificador usa diretamente o adaptador prospectivo:

```bash
python3 physionet2012/independent_lp.py \
  --input-format challenge2019 \
  --data-root physionet2019/data/training_setA \
  --output physionet2012/results_challenge2019_a_100/independent_lp.json \
  --blocks 100 --block-size 8 --sampling-scheme stratified \
  --reference-results physionet2012/results_challenge2019_a_100/results.json
```

Para as fontes orientadas por evento, substitua `--input-format` e os diretórios:

```bash
python3 physionet2012/independent_lp.py \
  --input-format challenge2009 \
  --data-root physionet2009/data/numerics_b \
  --output physionet2012/results_challenge2009_100/independent_lp.json \
  --blocks 100 --block-size 8 --sampling-scheme stratified \
  --reference-results physionet2012/results_challenge2009_100/results.json

python3 physionet2012/independent_lp.py \
  --input-format challenge2015 \
  --data-root physionet2015/data/selected \
  --output physionet2012/results_challenge2015_100/independent_lp.json \
  --blocks 100 --block-size 8 --sampling-scheme stratified \
  --reference-results physionet2012/results_challenge2015_100/results.json
```

`main.py` usa a implementação do solucionador disponível em `codigo/EMAR_SB_v4.py`. Se esse
arquivo não estiver incluído no pacote de distribuição, a execução independente
acima continua sendo o caminho de confirmação numérica, pois usa diretamente
`scipy.optimize.linprog` com HiGHS e não importa o solucionador principal.

O analisador não baixa dados automaticamente e não faz inferência sobre pacientes
sem alvo observável. Os downloads públicos de 2009, 2015 e 2019 são utilitários
separados. MIMIC-IV e eICU completos permanecem dependentes de acesso autorizado.
