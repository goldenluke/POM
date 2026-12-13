# Otimização certificada por perfis de obstrução

Este diretório contém experimentos novos e explicitamente exploratórios sobre
três hipóteses:

1. perfis distinguem kernels com o mesmo risco global;
2. testemunhas de limiar permitem triagem segura de candidatas;
3. contribuições duais por saída impõem condições necessárias a intervenções.

O núcleo exato inclui ainda a família paramétrica de estrelas uniformes. Para
um centro e \(n-1\) folhas, o script certifica
\(\mathfrak O_k=(k-1)/(n+k-2)\), \(\mathcal S=1/2\) e
\(\kappa=n\). Há verificação por enumeração racional para \(2\le n\le8\),
certificados primal--dual explícitos para todas essas ordens e uma prova Lean
geral na parametrização equivalente por folhas.

O módulo estrutural acrescenta a cota
\(\mathfrak O_k\ge[(k-1)/(\ell-1)]\mathfrak O_\ell\), uma construção que a
satura em todas as ordens, a redução de CLIQUE, a formulação MILP, o limite de
Helly por saídas ambíguas e a cota de estabilidade de priors fixados. O
gerador verifica racionalmente 501 subfamílias da construção extremal,
1.503 subfamílias das construções de potência \(p=1,2,3\),
confronta a MILP com 192 decisões de clique e registra um exemplo racional de
estabilidade. A MILP usa ponto flutuante como mecanismo de busca e é
confrontada com valores exatos; sua saída isolada não é tratada como
certificado racional.

O estudo sintético usa apenas a biblioteca padrão do Python e aritmética
`Fraction`. O estudo VitalDB reutiliza dados já revelados e, portanto, não é
tratado como nova confirmação.

## Ordem de reprodução

Execute a partir da raiz do projeto, com `pom_clinical_audit/src`, `vitaldb`
e este diretório no `PYTHONPATH`:

```bash
export PYTHONPATH=witness_optimization:vitaldb:pom_clinical_audit/src
python3 witness_optimization/run_core_certificates.py
python3 witness_optimization/run_structural_certificates.py
python3 witness_optimization/run_synthetic_screening.py
python3 witness_optimization/run_external_benchmark.py
python3 witness_optimization/run_vitaldb_exploratory.py --stage all --workers 8
python3 witness_optimization/run_constructive_search.py
python3 witness_optimization/run_lean_verification.py
python3 -m pytest -q witness_optimization/tests pom_clinical_audit/tests vitaldb/tests
python3 witness_optimization/audit_publication.py
python3 witness_optimization/build_publication_manifest.py
```

Os cinco primeiros comandos produzem certificados diagnósticos e estruturais,
os benchmarks sintético e externo e a enumeração clínica exploratória. A
busca construtiva usa o
catálogo exaustivo apenas como oráculo dos candidatos efetivamente avaliados;
o catálogo completo é usado depois para auditar a comparação. A auditoria
final confronta as afirmações quantitativas dos artigos com os resultados
estruturados.

A verificação Lean requer `lake` no `PATH` e o toolchain declarado em
`formalizacao/lean-toolchain`. Ela recompila o núcleo finito e registra, em
`results/lean_verification.json`, as 64 declarações auditadas, seus axiomas e
os hashes das fontes. Seu escopo não inclui o solver Python nem as afirmações
empíricas. Os Teoremas 3--8 e as Proposições 3--5 ainda não pertencem à
mecanização.

## Certificados estruturais

```bash
python3 witness_optimization/run_structural_certificates.py
```

O resultado registra:

- perfis exatos da construção extremal para \(2\le n\le8\);
- certificados primal--dual de todas as suas 501 subfamílias não vazias;
- 1.503 certificados de subfamílias para perdas de potência \(p=1,2,3\);
- coeficientes da cota vetorial para dimensões de ação 1 a 4;
- 192 comparações entre o limiar da MILP e a existência de clique em todos os
  grafos simples com quatro vértices;
- exemplos exatos da cota universal e do limite por saídas ambíguas;
- uma verificação racional da cota de estabilidade para um prior fixado.

## Benchmark externo

```bash
python3 witness_optimization/run_external_benchmark.py
```

O protocolo congela 48 representações independentes dos alvos para cada um
dos conjuntos sintético, Diabetes e Digits. Cada kernel tem 16 saídas e oito
fases equiprováveis. Os cinco priors iniciais são incluídos no custo da
triagem; a construção comum dos kernels fica fora de ambas as cronometragens.
As decisões de descarte usam somente limites inferiores recomputados com
`Fraction`.

O resultado observado foi negativo para eficiência: 2 de 144 soluções foram
evitadas, nenhuma em Diabetes ou Digits, e a triagem aumentou o tempo entre
173,5% e 182,1%. Não houve falso descarte, os melhores limites superiores
foram preservados e os gaps dos ótimos de catálogo ficaram abaixo de
\(1,2\times10^{-13}\). O experimento sustenta segurança até 256 históricos,
não aceleração geral.

## Estudo sintético

```bash
python3 witness_optimization/run_synthetic_screening.py
```

O catálogo contém todas as 1.820 composições de 12 unidades em cinco estados.
Há um histórico central de alvo 0, quatro folhas determinísticas de alvo 1 e
escalas unitárias. O quinto estado é privado do centro. O limiar incumbente é
`1/3`.

Os bancos de priors são fixados no código:

- banco esparso: os seis pares de folhas, com massas `2/3` no centro e `1/6`
  em cada folha do par;
- banco global: as seis permutações do padrão `(1,1,5,5)/12`, com prior ótimo
  `1/2` no centro e massas `(1,1,5,5)/24` nas folhas;
- banco combinado: união dos dois bancos.

O benchmark inclui o custo da triagem e o cálculo global exato dos
sobreviventes. As contagens de eliminação não são usadas para decidir a
correção: cada decisão é comparada posteriormente com o risco global exato de
todas as candidatas.

## Estudo exploratório VitalDB

O catálogo contém 1.107 alocações e 39 blocos, totalizando 43.173 problemas
minimax. O cache é aceito somente quando esquema, alocação, número de blocos e
fingerprint do caminho de certificação coincidem. Propostas numéricas que não
fecham o gap racional passam por reconstrução conjunta do vértice primal e do
prior; nenhuma tolerância é usada como prova de otimalidade.

Os tempos de cada banco são medidos separadamente. O total equivalente soma
construção dos kernels candidatos, avaliação dual, construção dos perfis
quando necessária e avaliação global dos sobreviventes. Ele é uma medida
comparativa desta máquina e não faz parte da garantia matemática de segurança.
