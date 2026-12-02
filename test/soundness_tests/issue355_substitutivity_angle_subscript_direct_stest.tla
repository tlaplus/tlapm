---- MODULE issue355_substitutivity_angle_subscript_direct_stest ----

\* Let x alternate between 1 and 0. Then <><<x' = 0>>_x holds,
\* but <><<x' = 0>>_1 is false because the constant subscript cannot change.

EXTENDS Naturals, TLAPS

VARIABLE x

F(v) == <><<x' = 0>>_v

THEOREM ASSUME x = 1, F(x) PROVE F(1)
<1> HIDE DEF F
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
