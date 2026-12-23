# Rook escape maxima on square boards of sides one through sixteen

## Original statement

Place at most one rook per square of an $n\times n$ board. Test each rook separately, keeping every other rook fixed. It must be able to reach a boundary square by steps to empty squares sharing a side. Turns are allowed. A rook already on the boundary can leave at once. Write $a(n)$ for the largest possible number of rooks.

The recorded values of $a(1),\ldots,a(16)$ in order are
$$(1,4,8,13,21,28,37,50,60,73,91,104,121,144,160,181).$$
The full board is valid for $n=2$ and invalid for $n=3$. In the latter case emptying just the center is optimal. At $n=4$ an optimal board leaves only $(2,4),(3,1),(3,2)$ empty, counting rows from the top and columns from the left starting at one.

## Source or original work

Nicholas Tran reported the first eight maxima. Andrew Howroyd supplied entries nine through sixteen in November 2026.

## Definitions and assumptions

The side length $n$ is a positive integer. Paths may share empty squares because rooks are tested one at a time. The occupied squares may be disconnected.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Maximum number of rooks with individual escape paths to the edge of a square board

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A335/A335445.seq

Paper 6b2b1143ca2843b0b399556e / 3 / root

SHA-256: cba7acbf3d8f7955a77d789596295656cc13c26ae414580ebe3ff91447592deb

OEIS A335445, revision 70, line 2, terms one through sixteen, lines 3 to 12 and 19 to 26, rules and example boards, line 31, extension credit

%S A335445 1,4,8,13,21,28,37,50,60,73,91,104,121,144,160,181
%N A335445 Maximum number of rooks within an n X n chessboard, where each rook has a path to an edge.
%C A335445 The puzzle can be visualized on an n X n chessboard. The goal is to maximize the number of rooks within the chessboard that can leave the grid without requiring another rook to move. An example invalid chessboard for a(3):
%C A335445     XXX
%C A335445     XXX
%C A335445     XXX
%C A335445 Here, the top and bottom rows of rooks can leave the chessboard. The middle row is invalid as the middle rook would not be able to leave the chessboard without one of the surrounding rooks having to move. A valid example chessboard for a(3):
%C A335445     XXX
%C A335445     X.X
%C A335445     XXX
%C A335445 Here, all rooks have free access to the outside of the grid.
%C A335445 This game is isomorphic to the Ship City problem proposed by Ilmer.
%C A335445 a(n) is given by n^2 + 1 minus the connected domination number of the graph formed from the n X n grid graph plus two additional vertices. One of these vertices is adjacent to all the vertices on the outside of the grid and the other is adjacent only to the other. - _Andrew Howroyd_, Nov 29 2026
%H A335445 Andrew Howroyd, <a href="/A335445/a335445.txt">Construction giving lower bound</a>, 2026.
%H A335445 V. Ilmer, <a href="https://veniamin-ilmer.github.io/ship-city">Ship City</a>.
%H A335445 Nicholas Tran, <a href="https://github.com/NicholasACTran/ship-city">Solution in ASP</a>.
%F A335445 a(3*k) >= 2*k*(3*k + 1); a(3*k+1) >= 6*k^2 + 6*k + 1; a(3*k+2) >= (2*k + 1)*(3*k + 4). Conjecturally these inequalities hold with equality. - _Andrew Howroyd_, Nov 29 2026
%e A335445 For n = 2, an example maximal solution is:
%e A335445    XX
%e A335445    XX
%e A335445 For n = 4, an example maximal solution is:
%e A335445    XXXX
%e A335445    XXX.
%e A335445    ..XX
%e A335445    XXXX
