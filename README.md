# Perfis de Obstrução Minimax

Repositório de pesquisa matemática sobre recuperabilidade de informação em representações estocásticas finitas, obstruções coletivas e otimização certificada de representações.

A questão central é: **quantos históricos são necessários para reproduzir o risco minimax de uma família completa?**

## Artigos

[Acessar o PDF completo](Teoria Matemática dos Perfis de Obstrução Minimax.pdf)

O documento reúne dois manuscritos em português, com resumos em inglês:

### 1. Teoria Matemática dos Perfis de Obstrução Minimax

- Dualidade minimax por medianas ponderadas e caracterização de testemunhas duais.
- Ordem crítica e limites dimensionais de Helly.
- Desigualdades universais, constantes ótimas e construções extremais.
- Caracterização da realizabilidade ampliada de perfis.
- Relações com teoria dos grafos e complexidade computacional.
- Monotonicidade sob pós-processamento e estabilidade em variação total.

### 2. Otimização Certificada de Representações por Testemunhas Minimax

- Seleção de representações em catálogos finitos sob restrições de orçamento.
- Triagem segura de candidatas por limites duais.
- Certificação racional primal–dual.
- Intervenções sobre representações e geração de cortes.
- Experimentos sintéticos, reanálise exploratória do VitalDB e benchmarks externos.

## Resultado matemático central

Para o perfil de obstrução minimax de ordem $k$, denotado por $\mathfrak{O}_k$, o primeiro artigo demonstra que, no modelo escalar considerado,

$$
\mathfrak{O}_k \geq \frac{k-1}{\ell-1}\mathfrak{O}_\ell,
\qquad 2 \leq k \leq \ell \leq n.
$$

A constante é ótima e pode ser atingida simultaneamente em todas as ordens por construções extremais. O resultado quantifica a relação entre obstruções locais e globais de recuperabilidade.

## Escopo e estágio da pesquisa

Este repositório disponibiliza inicialmente apenas os manuscritos em PDF. O código-fonte, as formalizações em Lean, os certificados computacionais e os materiais de reprodução experimental ainda não estão disponíveis neste repositório.

As garantias matemáticas são condicionais às hipóteses dos modelos estudados. A prioridade bibliográfica dos resultados permanece em investigação. Os resultados clínicos são exploratórios e não estabelecem utilidade clínica ou generalização populacional. A eficiência da triagem depende da instância.
