---- MODULE issue355_substitutivity_weak_fairness_stest ----

\* Let x always be 1. WF_1(x' = 0) holds vacuously because
\* <<x' = 0>>_1 is never enabled. WF_x(x' = 0) fails because
\* <<x' = 0>>_x is always enabled but never taken.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)

THEOREM ASSUME x = 1, Ap(LAMBDA y : WF_y(x' = 0), 1)
  PROVE  Ap(LAMBDA y : WF_y(x' = 0), x)
<1> HIDE DEF Ap
<1> QED OBVIOUS

=============================================================================
