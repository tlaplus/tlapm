---- MODULE issue355_substitutivity_square_subscript_stest ----

\* Let x be 1 initially and then 2 forever. [][x' = 0]_1 holds
\* because the constant subscript always stutters, but [][x' = 0]_x
\* fails on the first step, where x changes and x' = 2.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)

THEOREM ASSUME x = 1, Ap(LAMBDA y : [][x' = 0]_y, 1)
  PROVE  Ap(LAMBDA y : [][x' = 0]_y, x)
<1> HIDE DEF Ap
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
