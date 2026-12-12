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

    Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez, Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup, arXiv:2302.09647v2 (22 February 2023). Journal DOI 10.1007/s00009-023-02550-8. Section Six, Open Questions, Question 6.3 on printed and PDF page 19. Section Two on page 2 defines numerical semigroups, gaps, genus and multiplicity. Section Three on page 4 defines normalized ideals before Proposition Three point Three. Page 5 defines width before Proposition Three point Four. Remark Four point Nineteen on page 12 gives the earlier lower bounds. The authors ask for a better lower bound and for an upper bound on the width under inclusion. The two formulas in the statement are the bounds proved in the cited Trureturing dossier. The binomial bound improves the multiplicity-only estimate from multiplicity five onward. The paper’s pigeonhole estimate can be larger.

## Definitions and assumptions

    The semigroup contains zero, is closed under addition and has finite complement in the nonnegative integers. The order on normalized ideals is set inclusion.

## Source attribution

Authors: Laura Casabella, Marco D’Anna, Pedro A. García-Sánchez

Location: Section Six, Open Questions, Question 6.3 on printed and PDF page 19. Section Two on page 2 defines numerical semigroups, gaps, genus and multiplicity. Section Three on page 4 defines normalized ideals before Proposition Three point Three. Page 5 defines width before Proposition Three point Four. Remark Four point Nineteen on page 12 gives the earlier lower bounds.

Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez posed Question 6.3 and gave the earlier lower bounds. The cited Trureturing dossier proves the binomial lower bound and the residue coefficient upper bound. The upper bound uses the symmetric chain decomposition for products of chains due to N. G. de Bruijn, Ca. van Ebbenhorst Tengbergen, and D. Kruyswijk.

Previous manuscript commit: `de662bab6bc5ace97a98aff9aad6e90c8c3ef6f0`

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

Laura Casabella、Marco D’Anna 和 Pedro A. García-Sánchez，《数值半群的 Apéry 集与理想类幺半群》，arXiv:2302.09647v2（2023 年 2 月 22 日）。期刊 DOI 10.1007/s00009-023-02550-8。第 6 节第 19 页（印刷页与 PDF）的问题 6.3。第 2 节第 2 页定义数值半群、空缺、亏格和重数。第 3 节第 4 页命题 3.3 前定义规范化理想，第 5 页命题 3.4 前定义宽度。第 12 页备注 4.19 给出先前的下界。 作者询问能否改进包含序宽度的下界，以及能否给出上界。题面的两条公式来自所引 Trureturing 档案的书面解答。重数至少为五时，二项式界改进了仅依赖重数的下界。原文的鸽巢下界在某些半群上更大。

## Mathematical value

When the multiplicity is at least five, the binomial lower bound improves the lower bound that depends only on the multiplicity in the original paper. The upper bound takes the distribution of gaps across residue classes into account.

## 中文价值说明

当重数至少为五时，二项式下界改进了原文中仅依赖重数的下界。上界利用了空缺在各剩余类中的分布。
