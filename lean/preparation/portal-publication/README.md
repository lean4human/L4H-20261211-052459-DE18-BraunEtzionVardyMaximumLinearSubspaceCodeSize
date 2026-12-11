# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Basu–Kashyap conjecture on the maximum size of linear subspace codes

## Original statement

    For every prime power $q$ and every nonnegative integer $n$, the maximum cardinality of a linear subspace code in $\mathbb F_q^n$ is $2^n$. Equivalently, every such code $\mathcal U$ satisfies $|\mathcal U|\le 2^n$, and for each $q$ and $n$ there exists such a code with $|\mathcal U|=2^n$.

## Source or original work

    Pranab Basu and Navin Kashyap, The Lattice Structure of Linear Subspace Codes, first arXiv version, 2019. The first conjecture on page three gives the maximum-size formulation over all finite fields. The opening of Section Six on page twenty-two records the general bound as open. Michael Braun, Tuvi Etzion and Alexander Vardy posed the binary version in the first open problem of Section Five on page fifteen of their 2011 preprint, Linearity and Complements in Projective Space.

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

## Source attribution

Authors: Pranab Basu, Navin Kashyap

Location: First arXiv version of The Lattice Structure of Linear Subspace Codes, first conjecture of Section One on page three and the opening paragraph of Section Six on page twenty-two.

Michael Braun, Tuvi Etzion and Alexander Vardy posed the binary question and gave a coordinate construction attaining the proposed size. Pranab Basu and Navin Kashyap recorded the formulation over all finite fields as their first conjecture, credited Braun, Etzion and Vardy, and proved the bound for codes closed under intersection.

Previous manuscript commit: `35e2cf0ee0cc4003ac7b0276384cfb90f4fe551d`

## 中文题名

Basu–Kashyap 线性子空间码最大基数猜想

## 中文题面

对每个素数幂 $q$ 和每个非负整数 $n$，$\mathbb F_q^n$ 中线性子空间码的最大基数是 $2^n$。等价地，每个这样的码 $\mathcal U$ 都满足 $|\mathcal U|\le 2^n$，且对每组 $q$ 和 $n$ 都存在满足 $|\mathcal U|=2^n$ 的这样的码。

## 中文来源说明

Pranab Basu 和 Navin Kashyap，《线性子空间码的格结构》，二〇一九年预印本第一版。第三页第一条猜想给出任意有限域上的最大基数命题，第二十二页第六节开头将普遍上界列为开放问题。Michael Braun、Tuvi Etzion 和 Alexander Vardy 在二〇一一年预印本《射影空间中的线性与补》第一版第十五页第五节开放问题一提出二元原问。
