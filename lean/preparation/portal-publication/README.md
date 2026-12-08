# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The refined Bessis–Moussa–Villani lower bound in dimension three for three and at least five factors

## Original statement

    Let $n\ge 5$ be any integer, and let $H,K$ be complex Hermitian $3\times 3$ matrices. Form the set $\mathcal W_{n,3}$ of words with exactly $n$ copies of the first letter and three copies of the second. For each such word, let $w(e^H,e^K)$ be the matrix product obtained by substituting $e^H$ and $e^K$ for the two letters, respectively, in the order in which they occur. Does the following lower bound hold for every such $n,H,K$?
    
    $$
    \operatorname{Tr}\!\left(e^{nH+3K}\right)\le \frac{1}{\binom{n+3}{3}}\sum_{w\in\mathcal W_{n,3}}\operatorname{Tr}\!\left(w(e^H,e^K)\right).
    $$

## Source or original work

    Daniel Hägele states the exponential lower bound in §1 of arXiv:2611.00129v1. In §7(ii) he gives $P_n(x,y)\ge 0$ throughout $0\le x\le y<1$ as a sufficient condition for the stronger trace-power inequality in dimension three, which implies the exponential lower bound. His wording about this range is “We have not treated $n\ge 5$ here.”

## Definitions and assumptions

    The trace $\operatorname{Tr}$ is the ordinary, unnormalized matrix trace. The average is real because reversing a word in the Hermitian factors $e^H,e^K$ conjugates its trace. The trace of $e^{nH+3K}$ is real as well. Write $\mathcal A_{n,3}$ for the word average. Relabeling the letters gives $\mathcal A_{n,3}(e^H,e^K)=\mathcal A_{3,n}(e^K,e^H)$, and $nH+3K=3K+nH$, so the lower bounds for counts $(n,3)$ and $(3,n)$ are equivalent.
