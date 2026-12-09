# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hussain’s Question 4 on deterministic and arbitrary membership depth

## Original statement

    Let $\Sigma$ be a finite alphabet with $|\Sigma|\ge 2$, and let $L\subseteq\Sigma^*$ be closed under scattered subwords. For an integer $n\ge 1$, write $L(n)=L\cap\Sigma^n$.
    
    Both kinds of tree decide membership in $L(n)$ for every input in $\Sigma^n$. Each query reads one coordinate of the word. Every input has at least one compatible complete path, and every compatible complete path ends with its correct Boolean membership label. The depth of a tree is the maximum number of query nodes on a complete root-to-leaf path. A deterministic tree has exactly one unlabelled edge leaving the root, and edges leaving a query node have distinct letter labels. An arbitrary tree can have multiple unlabelled edges leaving the root and repeated letter labels at a query node. The corresponding minimum depths are $h_L^{\mathrm{md}}(n)$ and $h_L^{\mathrm{ma}}(n)$. Both are zero when $L(n)=\varnothing$.
    
    Is $h_L^{\mathrm{md}}(n)=h_L^{\mathrm{ma}}(n)$ for every such $\Sigma$, $L$ and $n$?

## Source or original work

    Shahid Hussain, Decision trees for subword-closed languages over arbitrary finite alphabets, arXiv:2611.27454v1 (20 November 2026). §6, Question 4, printed and PDF p. 19. “Do hᵐᵈ_L(n) and hᵐᵃ_L(n) coincide for every subword-closed language L and every n?” Section 2, Definitions 1 and 3–5 and 7–8, pp. 2–4, specifies the model. Proposition 1, pp. 5–6, gives the certificate characterization.

## Definitions and assumptions

    The alphabet has at least two letters, and $n$ is positive. If a word belongs to $L$, deleting any collection of positions while preserving the remaining order gives another word in $L$. Membership inputs range over all of $\Sigma^n$, including words outside $L(n)$.
