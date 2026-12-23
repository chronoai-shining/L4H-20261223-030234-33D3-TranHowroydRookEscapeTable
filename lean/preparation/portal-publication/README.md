# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rook escape maxima on square boards of sides one through sixteen

## Original statement

    Place at most one rook per square of an $n\times n$ board. Test each rook separately, keeping every other rook fixed. It must be able to reach a boundary square by steps to empty squares sharing a side. Turns are allowed. A rook already on the boundary can leave at once. Write $a(n)$ for the largest possible number of rooks.
    
    The recorded values of $a(1),\ldots,a(16)$ in order are
    $$(1,4,8,13,21,28,37,50,60,73,91,104,121,144,160,181).$$
    The full board is valid for $n=2$ and invalid for $n=3$. In the latter case emptying just the center is optimal. At $n=4$ an optimal board leaves only $(2,4),(3,1),(3,2)$ empty, counting rows from the top and columns from the left starting at one.

## Source or original work

    Nicholas Tran reported the first eight maxima. Andrew Howroyd supplied entries nine through sixteen in November 2026.

## Definitions and assumptions

    The side length $n$ is a positive integer. Paths may share empty squares because rooks are tested one at a time. The occupied squares may be disconnected.
