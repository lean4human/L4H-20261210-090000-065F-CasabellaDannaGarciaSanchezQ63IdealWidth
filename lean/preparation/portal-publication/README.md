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
