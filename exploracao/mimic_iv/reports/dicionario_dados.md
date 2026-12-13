# Dicionário de dados usado

Os códigos de laboratório e UTI foram validados diretamente em `d_labitems` e `d_items`; os registros validados estão em `results.json` no campo `dictionary`. A análise usa `subject_id`, `hadm_id`, `stay_id`, `charttime` e `storetime`, preservando o tempo de aquisição como desconhecido.

As variáveis incluem creatinina, ureia nitrogenada, sódio, potássio, cloreto, bicarbonato, frequência cardíaca, pressão sistólica, pressão diastólica e diurese. G0 cobre 0–6 h, G1 cobre 0–24 h, G4 cobre 6–24 h e G5 cobre 24–48 h; censura e ausência não são convertidas silenciosamente em zero.

A lista completa de variáveis, unidades e itemids está no arquivo `config/analysis.json`.
