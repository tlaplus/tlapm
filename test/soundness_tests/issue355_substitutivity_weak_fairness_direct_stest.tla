---- MODULE issue355_substitutivity_weak_fairness_direct_stest ----

\* Let x always be 1. WF_1(x' = 0) holds vacuously because
\* <<x' = 0>>_1 is never enabled. WF_x(x' = 0) fails because
\* <<x' = 0>>_x is always enabled but never taken.

EXTENDS Naturals, TLAPS

VARIABLE x

F(v) == WF_v(x' = 0)

THEOREM ASSUME x = 1, F(1) PROVE F(x)
<1> HIDE DEF F
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
