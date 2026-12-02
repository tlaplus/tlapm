---- MODULE issue355_substitutivity_square_subscript_direct_stest ----

\* Let x be 1 initially and then 2 forever. [][x' = 0]_1 holds
\* because the constant subscript always stutters, but [][x' = 0]_x
\* fails on the first step, where x changes and x' = 2.

EXTENDS Naturals, TLAPS

VARIABLE x

F(v) == [][x' = 0]_v

THEOREM ASSUME x = 1, F(1) PROVE F(x)
<1> HIDE DEF F
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
