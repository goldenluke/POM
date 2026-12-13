# Avaliação VitalDB por estágios

Este diretório contém o protocolo prospectivo, a auditoria restrita aos
índices públicos e gates fail-closed. Nenhum valor de sinal é necessário para
reproduzir o estado atual.

Auditoria de metadados:

```bash
cd vitaldb
python3 audit_metadata.py
```

Testes e congelamento:

```bash
PYTHONPATH=. python3 -m unittest discover -s tests -v
python3 freeze_protocol.py
```

Verificação dos estágios:

```bash
python3 stage_gate.py development
python3 stage_gate.py validation
python3 stage_gate.py confirmation
```

Execução e congelamento do desenvolvimento:

```bash
PYTHONPATH=.:../pom_clinical_audit/src python3 run_development.py
PYTHONPATH=.:../pom_clinical_audit/src python3 lock_after_development.py
```

Antes de baixar a validação, o código de todos os estágios futuros é
congelado por uma barreira adicional:

```bash
PYTHONPATH=.:../pom_clinical_audit/src python3 freeze_future_stages.py
python3 download_stage.py validation
PYTHONPATH=.:../pom_clinical_audit/src python3 run_validation.py
PYTHONPATH=.:../pom_clinical_audit/src python3 lock_after_validation.py
python3 download_stage.py confirmation
PYTHONPATH=.:../pom_clinical_audit/src python3 run_confirmation.py
```

Somente o desenvolvimento deve estar autorizado neste estado. A validação
exige `frozen_after_development.json`; a confirmação exige também
`frozen_after_validation.json`. Mudanças no protocolo invalidam os locks.

O protocolo corrente usa oito bits: um bit por pacote na referência uniforme,
com realocação entre pacotes sob custo fixo. Os desenhos de maior capacidade
rejeitados antes do cálculo dos alvos foram preservados por hash.

Os índices foram obtidos da API aberta do VitalDB, sob CC BY 4.0. Os arquivos
descomprimidos são vinculados por SHA-256 no protocolo.
