# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin's empirical recurrence for one-defect three-colour strips (OEIS A229535)

## Original statement

    For each positive integer $n$, let $a(n)$ count arrays $A\colon\{0,1\}\times\{0,\ldots,n-1\}\to\{0,1,2\}$ satisfying the following conditions.
    
    - For each $0\le j<n-1$ and each $i,i'\in\{0,1\}$, join the cells $(i,j)$ and $(i',j+1)$ by one bond. Exactly one of these bonds has equal colours at its two cells.
    - Read the cells in row-major order, with position $(i,j)$ having rank $in+j$. Whenever a colour occurs, every smaller colour must have occurred at an earlier position.
    
    Prove the empirical recurrence in OEIS A229535 for every integer $n\ge 5$:
    $$a(n)=4a(n-1)-8a(n-3)-4a(n-4).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences (OEIS), A229535 (entry dated 25 September 2013), FORMULA, first line.

## Definitions and assumptions

    The array has two rows and $n$ columns, with colours $0,1,2$ available. Bonds are precisely the horizontal and the two diagonal directions between consecutive columns. There are no within-column or periodic bonds. Colours need not all occur. The sequence has offset $1$, and $n\ge 5$ is the first range in which all predecessor indices in the recurrence are positive. The recurrence is an equality in $\mathbb{Z}$.
