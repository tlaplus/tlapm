---- MODULE issue355_substitutivity_declared_action_test ----

\* A declared action is not substitutive in a variable, but a constant
\* argument is. c = 1 rewrites D(c) to D(1).

EXTENDS Naturals, TLAPS

THEOREM ASSUME NEW CONSTANT c, NEW ACTION A(_), c = 1
PROVE  LET D(u) == A(u) IN D(c) => D(1)
<1> QED OBVIOUS

=============================================================================
