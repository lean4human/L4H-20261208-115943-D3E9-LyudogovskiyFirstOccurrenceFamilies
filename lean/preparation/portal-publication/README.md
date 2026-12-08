# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lyudogovskiy’s Conjecture 5.2 and Problem 6.2 on first-occurrence families of simplex layers

## Original statement

    For every integer $r\ge 2$, let $\delta_r=(r,r-1,\dots,2,1)$ be the staircase partition of size $T_r=r(r+1)/2$. Is it true that the first-occurrence layer $L_r(\tau(r))$ consists exactly of the partitions obtained from $\delta_r$ by adding one cell at an addable corner?
    
    The exact-layer threshold formula $\tau(r)=T_r+1$ from the companion Conjecture 5.1 gives the equivalent family at size $T_r+1$. The staircase has $r+1$ addable corners, so the asserted family contains exactly $r+1$ distinct partitions. The frozen proposition records the full set equalities at both sizes and this cardinality.

## Source or original work

    Fedor B. Lyudogovskiy, Simplex Stratification and Phase Boundaries in the Partition Graph, arXiv:2603.23228v1, 24 March 2026, DOI 10.48550/arXiv.2603.23228. §5.3, Conjecture 5.2, p. 9; §6, Problem 6.2 (First-occurrence families), p. 12; Definitions 2.1, 2.2 and 2.4, p. 3.

## Definitions and assumptions

    For a positive integer $n$, the vertices of the partition graph $G_n$ are all integer partitions of $n$. An edge joins distinct partitions when one is obtained from the other by transferring one unit from a positive part occurrence to a distinct part occurrence or a new part (a virtual zero), deleting any resulting zero and reordering. Repeated parts are retained with multiplicity.
    
    Let $\dim_{\mathrm{loc}}(\lambda)$ be the largest dimension of a simplex in the clique complex of $G_n$ containing $\lambda$, equivalently the maximum cardinality of a clique containing $\lambda$ minus one. Define
    $$
    L_r(n)=\{\lambda\vdash n:\dim_{\mathrm{loc}}(\lambda)=r\},\qquad
    \tau(r)=\min\{n\ge 1:L_r(n)\ne\varnothing\}.
    $$
    An addable corner is a cell outside the Ferrers diagram whose addition produces another Ferrers diagram. The staircase has zero-based cell coordinates $(i,j)$ with $i+j<r$.
