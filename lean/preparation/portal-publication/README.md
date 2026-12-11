# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do subgroup orders determine whether a Clifford code is a weak stabilizer code?

## Original statement

    Is there a single rule $F:\mathbb N^3\to\{\mathrm{false},\mathrm{true}\}$ such that, for every projective error model $(G,\pi)$ on $V$ and every Clifford code $W\subseteq V$ for that model,
    $$
    F\bigl(|L_{(G,\pi)}(W)|,\ |S_{(G,\pi)}(W)|,\ |G|\bigr)=\mathrm{true}
    \quad\Longleftrightarrow\quad
    W\text{ is a weak stabilizer code for }(G,\pi)?
    $$

## Source or original work

    Jonas Eidesen, Projective error models: Stabilizer codes, Clifford codes, and weak stabilizer codes. ArXiv preprint 2506.01843, version 3 dated 25 February 2026, Section 11, Question 11.1, page 22.

## Definitions and assumptions

    Let $G$ be any finite group and $V$ any nonzero finite-dimensional complex Hilbert space. Write $\mathbb T=\{z\in\mathbb C:|z|=1\}$ and let $q:\mathrm U(V)\to\mathrm{PU}(V)=\mathrm U(V)/(\mathbb T I_V)$ be the quotient by unit scalars. A projective error model consists of $G$ and a map $\pi:G\to\mathrm U(V)$ such that $q\circ\pi$ is an injective group homomorphism and the only subspaces invariant under every $\pi(g)$ are $0$ and $V$.
    
    A nonzero subspace $W\subseteq V$ is a Clifford code if there is a subgroup $H\le G$ preserving $W$, the restricted projective action of $H$ on $W$ is irreducible, and the projective representation induced from that action to $G$ is equivalent to $\pi$. Projective induction uses the multiplier of $\pi$.
    
    Let $P_W$ denote orthogonal projection onto $W$. The logical subgroup and the stabilizer subgroup are
    $$
    \begin{aligned}
    L_{(G,\pi)}(W)&=\{g\in G:P_W\pi(g)=\pi(g)P_W\},\\
    S_{(G,\pi)}(W)&=\{g\in G:\exists z\in\mathbb T,\ P_W\pi(g)P_W=zP_W\}.
    \end{aligned}
    $$
    A nonzero subspace $W$ is a weak stabilizer code if some subgroup $K\le G$ and function $f:K\to\mathbb T$ satisfy
    $$
    W=\{v\in V:\pi(k)v=f(k)v\ \text{for all }k\in K\}.
    $$
