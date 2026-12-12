# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Casabella–D’Anna–García-Sánchez Question 6.3 on the width of normalized ideals under inclusion

## Original statement

    Let $S$ be a numerical semigroup, a cofinite additive submonoid of $\mathbb N_0$. Let $m=\min(S\setminus\{0\})$ be its multiplicity, let $G=\mathbb N_0\setminus S$ be its gap set, and let $g=|G|$ be its genus. For $1\le i<m$, let $k_i=|\{n\in G:n\equiv i\pmod m\}|$.
    
    A normalized ideal of $S$ is a set $I\subseteq\mathbb N_0$ with $0\in I$ and $I+S\subseteq I$. Let $w(S)$ be the largest size of an antichain of these ideals ordered by inclusion.
    
    Prove the following bounds for every numerical semigroup $S$.
    
    $$
    \binom{m-1}{\lfloor(m-1)/2\rfloor}
    \ \le\ w(S)\ \le\
    [x^{\lfloor g/2\rfloor}]\prod_{i=1}^{m-1}\left(\sum_{j=0}^{k_i}x^j\right).
    $$
    
    Here $[x^a]P(x)$ denotes the coefficient of $x^a$ in $P(x)$. For $m=1$, the product is empty and equals $1$, and both bounds are $1$.

## Source or original work

    Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez, Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup, arXiv:2302.09647v2 (22 February 2023). Journal DOI 10.1007/s00009-023-02550-8. §6, Question 6.3, p. 19 (printed and PDF). Numerical semigroups are defined on p. 2 in §2, normalized ideals on p. 4 in §3, and width on p. 5 before Proposition 3.4. Remark 4.19 on p. 11 gives the earlier lower bounds.

## Definitions and assumptions

    The semigroup contains zero, is closed under addition and has finite complement in the nonnegative integers. The order on normalized ideals is set inclusion.

## Source attribution

Authors: Laura Casabella, Marco D’Anna, Pedro A. García-Sánchez

Location: §6, Question 6.3, p. 19 (printed and PDF). Numerical semigroups are defined on p. 2 in §2, normalized ideals on p. 4 in §3, and width on p. 5 before Proposition 3.4. Remark 4.19 on p. 11 gives the earlier lower bounds.

Casabella, D’Anna, and García-Sánchez posed Question 6.3 and gave earlier lower bounds in Remark 4.19. The cited TrureTuring dossier supplies a written proof of the binomial lower bound and residue coefficient upper bound. It also computes the maximum width at fixed multiplicity and genus.

Previous manuscript commit: `e56320eaf4dbfd3de7f19a7f084e2c17edaeea62`

## 中文题名

Casabella–D’Anna–García-Sánchez 问题 6.3：规范化理想按包含排序的宽度

## 中文题面

设 $S$ 为数值半群，即 $\mathbb N_0$ 中余集有限的加法子幺半群。记 $m=\min(S\setminus\{0\})$ 为其重数，$G=\mathbb N_0\setminus S$ 为其空缺集，$g=|G|$ 为其亏格。对 $1\le i<m$，令 $k_i=|\{n\in G:n\equiv i\pmod m\}|$。

$S$ 的规范化理想是满足 $0\in I$ 且 $I+S\subseteq I$ 的集合 $I\subseteq\mathbb N_0$。所有规范化理想按包含关系排序，记 $w(S)$ 为该偏序中反链的最大大小。

证明每个数值半群 $S$ 都满足以下上下界。

$$
\binom{m-1}{\lfloor(m-1)/2\rfloor}
\ \le\ w(S)\ \le\
[x^{\lfloor g/2\rfloor}]\prod_{i=1}^{m-1}\left(\sum_{j=0}^{k_i}x^j\right).
$$

其中 $[x^a]P(x)$ 表示 $P(x)$ 中 $x^a$ 的系数。若 $m=1$，空积取 $1$，两侧的界均为 $1$。

## 中文假设

半群包含零、对加法封闭，并且在非负整数中的余集有限。规范化理想之间的次序为集合包含。

## 中文来源说明

Laura Casabella、Marco D’Anna 和 Pedro A. García-Sánchez，《数值半群的 Apéry 集与理想类幺半群》，arXiv:2302.09647v2（2023 年 2 月 22 日）。 期刊 DOI 10.1007/s00009-023-02550-8。第 6 节问题 6.3，印刷页与 PDF 均为第 19 页。数值半群见第 2 页第 2 节，规范化理想见第 4 页第 3 节，宽度见第 5 页命题 3.4 前。已有下界见第 11 页备注 4.19。

## Mathematical value

When the multiplicity is at least five, the binomial lower bound improves the lower bound that depends only on the multiplicity in the original paper. The upper bound takes the distribution of gaps across residue classes into account.

## 中文价值说明

当重数至少为五时，二项式下界改进了原文中仅依赖重数的下界。上界利用了空缺在各剩余类中的分布。
