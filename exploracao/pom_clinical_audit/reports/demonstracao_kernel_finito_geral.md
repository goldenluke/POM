# Demonstração exata em um kernel estocástico finito não estrelado

## Instância

Considere três históricos, três saídas e escalas unitárias:

$$
K=\begin{pmatrix}
1/2&1/2&0\\
1/2&0&1/2\\
0&1/2&1/2
\end{pmatrix},\qquad g=(0,0,1).
$$

Todas as linhas são estocásticas; não há folhas determinísticas. O suporte forma um ciclo de sobreposições.

## Certificado global

O decodificador certificado é $a=(0, 2/3, 2/3)$ e a mistura dual é $\lambda=(1/3, 1/3, 1/3)$. A recomputação racional por medianas ponderadas fornece

$$
\mathcal S=1/3,\qquad
\max_{|J|\le 2}\mathcal S_J=1/4,\qquad
\Delta_{\mathrm{col}}=1/12.
$$

Os limites primal e dual coincidem, a folga é zero e os três históricos ativos atingem o risco global.

## Perfil

| Ordem | Risco acumulado | Testemunha |
|---:|---:|---|
| 1 | 0 | `[0]` |
| 2 | 1/4 | `[0, 2]` |
| 3 | 1/3 | `[0, 1, 2]` |


A primeira obstrução estritamente coletiva e a ordem crítica são ambas iguais a 3. O limite universal de Helly, já truncado pelo número de históricos, é 3 e é atingido nesta instância.

## Cuidado sobre suportes duais

O suporte de uma mistura ótima é sempre uma testemunha, mas não precisa ser uma testemunha de cardinalidade mínima. Em uma instância com dois históricos duplicados de alvo zero e um histórico de alvo um, a mistura $(1/4,1/4,1/2)$ é ótima e tem suporte três, enquanto a ordem crítica é dois. Portanto, a ordem crítica é o **menor** suporte entre todas as misturas ótimas, não o tamanho de uma mistura ótima arbitrária.

## Escopo

Esta é uma verificação matemática sintética. Ela demonstra a dualidade, a certificação racional, o excesso coletivo e a interpretação por suporte em uma instância geral pequena; não constitui evidência clínica nem estabelece prioridade bibliográfica.
