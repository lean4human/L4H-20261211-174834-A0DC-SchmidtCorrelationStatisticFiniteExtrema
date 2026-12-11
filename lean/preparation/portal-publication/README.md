# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite extrema of Schmidt’s generating-function correlation statistic

## Original statement

    Fix an invertible real lower triangular kernel $D$ on the positive integers. Write $A=D^{-1}$ and $c_k=[q^k]C(q)$. The correlation statistic is
    
    $$
    S_n(C)=\sum_{k=1}^{n}c_k^2,\qquad
    W_n(D)=\sum_{k=1}^{n}A(n,k)^2,\qquad
    r_n(C,D)=\frac{\sum_{k=1}^{n}|c_k A(n,k)|}{n\sqrt{S_n(C)W_n(D)}},\qquad
    R(C,D)=\sum_{n=1}^{\infty}r_n(C,D).
    $$
    
    For each of the two classes $C\in\mathbb{Q}[[q]]$ with $C(0)\ne 0$ and $C\in\mathbb{Z}[[q]]$ with $C(0)=1$, can one find a concrete $C$ whose finite score $R(C,D)$ is a maximum or a minimum over the series with defined rows and finite scores in that class? Must such an extremizer exist for every such kernel?

## Source or original work

    Maxie Dion Schmidt, Factorization Theorems and Canonical Representations for Generating Functions of Special Sums, Georgia Institute of Technology doctoral dissertation, 2022. Question Five dot Eighty-Six, printed pages seventy-nine to eighty.

## Definitions and assumptions

    For every $N\ge 1$, the leading $N\times N$ block of $D$ is invertible, and the corresponding block of $A$ is its inverse. Follow the printed row formula and require $S_n(C)W_n(D)>0$ for every $n\ge 1$. A score is finite when the row partial sums converge to a real number. The mathematical target asks the existence question for real kernels, which include the integer kernel of the written counterexample.
