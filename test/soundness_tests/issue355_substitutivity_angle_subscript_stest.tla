---- MODULE issue355_substitutivity_angle_subscript_stest ----

\* Let x alternate between 1 and 0. Then <><<x' = 0>>_x holds,
\* but <><<x' = 0>>_1 is false because the constant subscript cannot change.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)

THEOREM ASSUME x = 1, Ap(LAMBDA y : <><<x' = 0>>_y, x)
  PROVE  Ap(LAMBDA y : <><<x' = 0>>_y, 1)
<1> HIDE DEF Ap
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
