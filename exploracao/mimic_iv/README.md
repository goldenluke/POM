# Aplicação EAL–MIMIC-IV

Este subprojeto executa uma aplicação empírica delimitada da Especificação para Auditoria Longitudinal (EAL) e do Perfil de Obstruções Minimax (POM) no MIMIC-IV Clinical Database Demo 2.2.

Fonte dos dados: [PhysioNet MIMIC-IV Clinical Database Demo](https://physionet.org/content/mimic-iv-demo/2.2/), DOI `10.13026/dp1f-ex47`. O ZIP oficial é mantido fora do código analítico em `../mimic_iv_demo_2.2.zip`; seus arquivos internos passam pelo `SHA256SUMS.txt` distribuído pelo PhysioNet.

## Execução

```bash
python3 mimic_iv/main.py \
  --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2
```

Verificação local:

```bash
python3 -m py_compile mimic_iv/main.py mimic_iv/src/*.py mimic_iv/tests/*.py
PYTHONPATH=mimic_iv:codigo python3 -m unittest discover -s mimic_iv/tests -v
```

Saídas:

- `results/results.json`: resultados, parâmetros, hashes, coorte e estados de qualidade;
- `results/cohort.csv`, `results/targets.csv` e `results/target_counts.csv`: seleção, alvos e contagens efetivas por divisão;
- `results/recoverability.csv`, `results/geometry.csv` e `results/geometry_witnesses.csv`: `E_L`, `omega(r)`, distribuições, pares testemunha e comparações geométricas;
- `results/pom_profile.csv`, `results/pom_subsets.csv` e `results/pom_sensitivity.csv`: perfil exaustivo dos 255 subconjuntos, matriz de 21 cenários e descritores de estados, suportes e conectividade;
- `results/pom_positive_kernel.json`, `results/pom_positive_certificates.json`, `results/pom_positive_profile.csv` e `results/pom_positive_subsets.csv`: reprodução independente do cenário coletivo positivo;
- `reports/relatorio_cientifico.md`: parecer empírico com resultados favoráveis e desfavoráveis;
- `reports/dicionario_dados.md`: mapeamento dos códigos validados;
- `figures/curvas_E_L.svg`, `figures/curvas_omega.svg` e `figures/perfil_POM.svg`: gráficos derivados dos cálculos.

## Delimitações

A coorte seleciona a primeira estada de UTI elegível por `subject_id`, vinculada a `hadm_id`. As entradas usam os primeiros 6 h. G0 cobre 0–6 h retrospectivamente; G1 cobre 0–24 h de forma parcialmente retrospectiva; G4 cobre 6–24 h prospectivamente; G5 cobre 24–48 h prospectivamente e é censurado quando a estada não cobre a janela. `charttime` é um tempo documentado, não uma atestação de aquisição ou disponibilidade legítima.

R0 é mantida como sequência de eventos tipados. R1–R4 são vetores fixos explicitamente definidos; R5 é PCA ajustada somente no conjunto de treino; R6 não é executada sem uma justificativa computacional e amostral adicional; R7 é um mecanismo finito controlado, não um kernel estimado de erro clínico. `E_L` usa a fórmula minimax com fator `1/2` e penalização `L*d`; `omega(r)` é calculado separadamente como módulo de oscilação por raio. O POM principal enumera os 255 subconjuntos não vazios dos oito históricos, e não é apresentado como risco clínico.

A matriz de sensibilidade varia cardinalidade dos históricos, estados induzidos por mascaramento/ruído/quantização, escalas homogêneas e heterogêneas, alvos G0/G1/G4/G5 e dimensões/domínios de creatinina, BUN e diurese. Os descritores de sobreposição e conectividade são diagnósticos da instância; não são apresentados como teoremas.

O demo tem 100 pacientes e serve para avaliar o pipeline e a coerência matemática. Nenhum resultado deve ser extrapolado para população hospitalar, prognóstico, causalidade ou superioridade clínica.
