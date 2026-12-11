# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Braun–Etzion–Vardy conjecture on the maximum size of linear subspace codes

## Original statement

    For every prime power $q$ and every nonnegative integer $n$, the maximum cardinality of a linear subspace code in $\mathbb F_q^n$ is $2^n$. Equivalently, every such code $\mathcal U$ satisfies $|\mathcal U|\le 2^n$, and for each $q$ and $n$ there exists such a code with $|\mathcal U|=2^n$.

## Source or original work

    M. Braun, T. Etzion and A. Vardy, Linearity and complements in projective space, Linear Algebra and its Applications, volume 438, issue 1, 2013, pages 57 to 70. Basu and Kashyap restate the conjecture in their first conjecture on page three and record it as open in the first paragraph of their conclusion on page twenty-two.

## Definitions and assumptions

    Let $\mathcal P_q(n)$ be the set of all linear subspaces of $\mathbb F_q^n$. For $X,Y\in\mathcal P_q(n)$, the subspace distance is
    $$
    d_S(X,Y)=\dim X+\dim Y-2\dim(X\cap Y).
    $$
    A subset $\mathcal U\subseteq\mathcal P_q(n)$ is a linear subspace code if it contains the zero subspace $\{0\}$ and admits an operation $\boxplus\colon\mathcal U\times\mathcal U\to\mathcal U$ that makes $\mathcal U$ an abelian group with identity $\{0\}$. It must satisfy $X\boxplus X=\{0\}$ for every $X\in\mathcal U$ and
    $$
    d_S(X\boxplus Y_1,X\boxplus Y_2)=d_S(Y_1,Y_2)
    $$
    for every $X,Y_1,Y_2\in\mathcal U$. The upper bound ranges over all codes satisfying these conditions.
