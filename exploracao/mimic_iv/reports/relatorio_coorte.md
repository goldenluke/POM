# Relatório de seleção da coorte

| Etapa | Contagem |
|---|---:|
| Pessoas no arquivo `patients` | 100 |
| Internações no arquivo `admissions` | 275 |
| Registros de `icustays` | 140 |
| Estadas após integridade e duração mínima de 6.0 h | 137 |
| Primeira estada elegível por paciente | 99 |

## Exclusões na ligação estrutural

- `missing_patient`: 0.
- `missing_admission`: 0.
- `invalid_time`: 0.
- `shorter_than_input`: 3.

A seleção preserva `subject_id`, `hadm_id` e `stay_id`. A duração mínima de seis horas é suficiente para a janela de entrada; ela não garante cobertura para G1 em 24 horas nem para G5 em 24–48 horas. Esses casos são classificados por status de alvo, não descartados silenciosamente.
