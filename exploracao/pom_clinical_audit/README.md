# Piloto público de auditoria minimax clínica

Este diretório contém uma execução reproduzível da auditoria de representações de PAM não invasiva nos demos locais do MIMIC-IV e do eICU-CRD. A execução é metodológica e não confirmatória: não usa as bases completas credenciadas, não valida utilidade clínica e não equipara o relógio retrospectivo do eICU ao corte por `storetime` do MIMIC.

## Execução

Na raiz do repositório:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/run_pilot.py
```

Testes:

```bash
PYTHONPATH=pom_clinical_audit/src python3 -m unittest discover -s pom_clinical_audit/tests -v
```

## Núcleo matemático para kernels finitos

O pacote `pom_audit.general_kernel` implementa a formulação dual geral por medianas ponderadas. O solucionador numérico propõe um decodificador e uma mistura dual; o verificador recompõe, em aritmética `Fraction`, as perdas primais, o valor Bayes dual, os subgradientes balanceados, a folga e o suporte testemunha. Uma saída só recebe status `exact` quando os limites coincidem exatamente.

Entrada mínima:

```json
{
  "kernel": [["1/2", "1/2", "0"], ["1/2", "0", "1/2"], ["0", "1/2", "1/2"]],
  "targets": ["0", "0", "1"],
  "scales": ["1", "1", "1"]
}
```

Após instalação local do pacote, a interface é:

```bash
pom-audit problema.json --profile --output certificado.json
```

Sem instalação, o mesmo comando pode ser executado como módulo:

```bash
PYTHONPATH=pom_clinical_audit/src python3 -m pom_audit.cli pom_clinical_audit/examples/cycle_kernel.json --profile
```

O perfil exaustivo é destinado a famílias pequenas. O suporte de um prior ótimo é sempre uma testemunha exata, mas não é rotulado como cardinalmente mínimo sem a busca adicional. A demonstração reproduzível do ciclo estocástico não estrelado é gerada por:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/run_general_kernel_demo.py
```

Ela produz `results/general_kernel_theory_demo/certificate.json`, o respectivo manifesto de hashes e `reports/demonstracao_kernel_finito_geral.md`.

Uma auditoria determinística adicional confronta o solucionador com o
verificador racional independente em kernels pequenos pseudoaleatórios:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/scripts/audit_randomized_kernels.py --cases 100
```

Essa rotina é um teste de regressão reproduzível. Ela não substitui a prova
universal, não estabelece originalidade e não mede desempenho estatístico.

## Seleção de representações sob orçamento

Um catálogo finito de kernels, custos, alvos e escalas pode ser comparado por
certificados racionais:

```bash
PYTHONPATH=pom_clinical_audit/src python3 -m pom_audit.intervention_cli \
  pom_clinical_audit/examples/intervention_catalog.json
```

Após instalação, o comando equivalente é `pom-audit-select`. O exemplo inclui
uma composição exata por pós-processamento estocástico; além de certificar
cada risco, a saída verifica a desigualdade de Jensen história a história. O
artefato com manifesto de hashes é regenerado por:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/run_intervention_demo.py
```

A otimalidade é relativa ao catálogo e à função de custo declarados. A rotina
não prova que o catálogo é completo nem que o custo captura aquisição,
privacidade, latência ou utilidade clínica.

Entradas esperadas:

- `mimic_iv_demo/mimic-iv-clinical-database-demo-2.2/`
- `eicu_demo/eicu-crd-demo-2.0.1/`

Saídas principais:

- `results/public_demo_pilot/results.json`: resultados estruturados, sem identificadores;
- `results/public_demo_pilot/manifest.json`: hashes de fontes, código e configuração;
- `reports/auditoria_minimax_bases_publicas.md`: relatório científico autocontido.

## Escopo implementado

- primeira internação elegível por paciente;
- alvo pré-compressão: proporção dos registros de PAM abaixo de 65 mmHg;
- corte estrito de disponibilidade no MIMIC e contrato retrospectivo separado no eICU;
- 46 representações de payload lógico nominal igual;
- canais C0, C1, sensibilidades e controles de máscara vazia;
- risco global, pior par, excesso coletivo, perfil completo em bloco de oito e certificados racionais;
- estratégias G0–G8, incluindo referência exaustiva;
- mediana, ridge, boosting e MLP com integração exata sobre máscaras;
- bootstrap descritivo, permutação condicional do alvo e manifesto de evidência.

O caminho analítico `common_atom_private_support_formula` certifica exatamente o caso observado em que a máscara vazia é o único estado comum e todos os demais estados são privados. Nessa geometria, `S = q(max g - min g)/2 = O₂`, portanto a troca das estatísticas não pode alterar o risco enquanto não criar ou remover colisões parciais.

## Estudo exploratório de sobreposições parciais

O segundo estudo usa os conjuntos públicos A, B e C do PhysioNet Challenge 2012. O conjunto A é separado, por sementes fixas, em uma partição usada somente para selecionar a geometria do codec e outra usada para calcular os riscos após o congelamento. Os conjuntos B e C são carregados somente depois que o codec foi gravado. O procedimento preserva a posição e a máscara dos quatro pacotes de seis horas; a intervenção selecionada arredonda a média de PAM de cada pacote em passos de 10 mmHg e omite a contagem de observações.

Execução:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/run_exploratory_overlap.py
```

Entradas esperadas:

- `physionet.org/files/challenge-2012/1.0.0/set-a/`;
- `physionet.org/files/challenge-2012/1.0.0/set-b/`;
- `physionet.org/files/challenge-2012/1.0.0/set-c/`.

Saídas principais:

- `configs/frozen_partial_overlap_codec.json`: especificação congelada e determinística do codec;
- `results/exploratory_partial_overlap/results.json`: geometria, riscos, controles, perfil exato e permutação;
- `results/exploratory_partial_overlap/manifest.json`: hashes das fontes, código, configuração e resultados;
- `reports/estudo_exploratorio_sobreposicoes_parciais.md`: artigo técnico autocontido.

Este estudo é exploratório. A seleção do codec não usa o alvo e as fontes externas não participam do congelamento, mas os dados já estavam disponíveis localmente e não constituem uma coorte clínica independente prospectivamente reservada. O aumento do risco sob o codec mais grosseiro torna as colisões parciais auditáveis; não representa melhora de recuperabilidade nem validação clínica. A permutação avalia especificidade em relação aos alvos, enquanto os controles sem falha, condicionados à recepção de ao menos um pacote e restritos à máscara vazia distinguem as possíveis origens da obstrução.

## Calibração do canal por disponibilidade observada

O terceiro estudo usa `charttime` e `storetime` do MIMIC-IV Demo para estimar, sem consultar o alvo, a distribuição conjunta das máscaras de pacotes. Um pacote está disponível quando todas as suas observações foram armazenadas até o fim do intervalo acrescido de 60 minutos. Vinte e cinco pacientes calibram o canal e 24 pacientes distintos formam três blocos de avaliação. A fonte já foi consultada e é pequena; a análise é calibração metodológica, não confirmação.

Execução:

```bash
PYTHONPATH=pom_clinical_audit/src python3 pom_clinical_audit/run_empirical_availability.py
```

Saídas principais:

- `configs/frozen_empirical_availability_channel.json`: distribuição conjunta congelada;
- `configs/confirmatory_protocol.json`: contrato analisável por máquina para uma fonte futura;
- `results/empirical_availability_calibration/results.json`: riscos, perfil, controles, sensibilidades e auditoria da ponte com estrelas;
- `results/empirical_availability_calibration/manifest.json`: hashes das fontes, código, configurações e resultados;
- `reports/calibracao_canal_empirico_disponibilidade.md`: artigo técnico autocontido.

A ponte kernel–estrela é testada, não presumida. O procedimento procura uma atribuição injetiva de folhas a saídas positivas de um centro, mede o resíduo máximo em variação total e calcula o raio de estabilidade do risco. Se a família completa não admitir a estrutura ou se o raio for vacuoso, o resultado permanece no problema minimax finito geral.

O validador confirmatório é fail-closed: fonte ausente, fonte já utilizada, falta de relógio de disponibilidade, identidade de paciente, tamanho amostral, hash, aprovação ou cegamento dos alvos interrompem a análise sem produzir uma alegação confirmatória.
