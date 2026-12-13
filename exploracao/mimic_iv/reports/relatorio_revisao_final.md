# Relatório de revisão matemática, computacional e editorial

## Escopo

Este relatório registra a auditoria final do manuscrito [artigo_recuperabilidade_renal.md](../artigo_recuperabilidade_renal.md) e dos artefatos analíticos do estudo. A conferência foi feita contra o código de extração, os arquivos derivados, os certificados racionais e o verificador independente local.

## Correções incorporadas

### Testemunhas G1, G4 e G5

A tabela de testemunhas foi recalculada a partir de `recoverability.csv` e `targets.csv`.

- Para G1/G4, 79 estadas possuem ambos os alvos observados: 62 têm valores iguais e 17 têm valores diferentes.
- Para R5 e G5, a testemunha em `L=1` é `[32119961, 39880770]`, com valores `5,9` e `0,7`, distância L1 escalada `1,079211251449...` e

  \[
  E_1=\frac{5,2-1,079211251449\ldots}{2}
      =2,060394374275\ldots.
  \]

- O par `[32119961, 32391858]` permanece testemunha de R1 para G5 em `L=1`, com valores `5,9` e `0,5` e `E_1=1,695`.
- A ausência de testemunha de G5 em R2 e R4 no limiar `L=1` é registrada como ausência de máximo naquele limiar, não como ausência do alvo.

Assim, a coincidência entre os valores publicados de G1 e G4 é uma propriedade dos pares testemunha observados, e não uma identidade entre os alvos.

### Perfil exato de obstruções

O cenário coletivo publicado usa oito históricos, 371 estados observacionais, mascaramento `1/5`, ruído total `1/10` e enumeração de 255 subconjuntos não vazios. O kernel é produto independente entre coordenadas; uma coordenada observada tem massas `1/5` em `None`, `7/10` no bin original e `1/20` em cada vizinho. Coordenadas ausentes permanecem `None`; não há truncamento ou renormalização nas fronteiras.

O certificado publicado confirma:

\[
\mathcal S=\frac{1198989}{33520000},\qquad
\mathcal U_2=\frac{17}{500},\qquad
\mathcal S-\mathcal U_2=\frac{59309}{33520000}>0.
\]

O perfil racional é:

| `k` | valor exato |
|---:|---:|
| 1 | `0` |
| 2 | `17/500` |
| 3 | `284741/8100000` |
| 4 | `297389/8380000` |
| 5 | `1198989/33520000` |
| 6 | `1198989/33520000` |
| 7 | `1198989/33520000` |
| 8 | `1198989/33520000` |

Foram separadas duas definições que não devem ser confundidas:

\[
k_{\mathrm{em}}=\min\{k:\mathfrak O_k>\mathfrak O_2\}=3
\]

é a primeira obstrução coletiva estrita em relação à cota pareada, enquanto

\[
\kappa_{\mathrm{obs}}=\min\{k:\mathfrak O_k=\mathcal S\}=5
\]

é a ordem crítica global. O domínio do perfil é `k=1,...,8`, não um intervalo `[2,2]`.

### Sensibilidade

Após o reparo racional dos decodificadores ativos, a matriz de 21 cenários foi classificada como:

| Classe | Número |
|---|---:|
| excesso coletivo certificado | 1 |
| igualdade certificada entre risco global e maior cota pareada | 20 |
| inconclusivo | 0 |

Essa contagem é descritiva da matriz pré-especificada. Não é uma probabilidade clínica e não autoriza extrapolação para outros kernels.

### Reparo matemático-computacional

O caminho de cálculo foi reforçado em `codigo/EMAR_SB_v4.py` com solução exata por frações do sistema ativo e verificação das restrições de risco. Quando a região ativa permite o reparo, o certificado é marcado como `active_exact_repair`; os casos de pares exatos permanecem marcados como `exact_pair`. O módulo `mimic_iv/src/independent_pom.py` verifica o problema publicado sem chamar o otimizador usado na geração.

Os campos `lower_exact_k`, `upper_exact_k`, `lower_exact` e `upper_exact` foram adicionados ao perfil para impedir que uma igualdade seja inferida apenas por tolerância de ponto flutuante.

## Artefatos auditáveis

| Função | Arquivo |
|---|---|
| execução principal | `mimic_iv/main.py` |
| implementação e testes do POM | `mimic_iv/src/`, `mimic_iv/tests/` |
| solver e reparo exato | `codigo/EMAR_SB_v4.py` |
| kernel racional publicado | `mimic_iv/results/pom_positive_kernel.json` |
| certificados publicados | `mimic_iv/results/pom_positive_certificates.json` |
| perfil exato | `mimic_iv/results/pom_positive_profile.csv` |
| subconjuntos derivados | `mimic_iv/results/pom_positive_subsets.csv` |
| coorte, alvos e limites | `mimic_iv/results/cohort.csv`, `targets.csv`, `recoverability.csv` |
| proveniência e hashes | `mimic_iv/results/provenance_manifest.json`, `mimic_iv_demo/mimic-iv-clinical-database-demo-2.2/SHA256SUMS.txt` |

O arquivo externo denominado `certificados_pom_independentes.zip` e o script `verificar_pom.py` não foram localizados no workspace. A verificação realizada usa o artefato racional publicado e o verificador independente local, cujo resultado é reportado no `results.json` como `conforme`.

## Reprodução

Com o conjunto de dados autorizado disponível, a execução principal é:

```text
python3 mimic_iv/main.py --data-root mimic_iv_demo/mimic-iv-clinical-database-demo-2.2
```

A verificação independente do cenário positivo pode ser executada com:

```text
PYTHONPATH=mimic_iv:codigo python3 -c "from src.independent_pom import verify_published_problem; print(verify_published_problem('mimic_iv/results/pom_positive_kernel.json'))"
```

Os arquivos derivados não substituem as condições de acesso, desidentificação e governança do MIMIC-IV.

## Verificações finais

- compilação sintática de `mimic_iv/src/pom.py` e `codigo/EMAR_SB_v4.py`;
- suíte local de testes unitários;
- soma racional das massas de todas as linhas do kernel;
- factibilidade do decodificador e da mistura dual;
- igualdade primal–dual nos certificados publicados;
- conferência das oito linhas-base, alvos e testemunhas do perfil;
- conferência das 21 classificações de sensibilidade;
- conferência editorial dos pontos G5/R5, massa de sobreposição versus Jaccard, emergência coletiva versus ordem crítica e domínio do perfil.

