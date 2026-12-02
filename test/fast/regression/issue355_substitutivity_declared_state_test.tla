---- MODULE issue355_substitutivity_declared_state_test ----

\* A declared state operator is not substitutive in a variable, but a
\* constant argument is. c = 1 rewrites D(c) to D(1).

EXTENDS Naturals, TLAPS

THEOREM ASSUME NEW CONSTANT c, NEW STATE S(_), c = 1
PROVE  LET D(u) == S(u) IN D(c) => D(1)
<1> QED OBVIOUS

=============================================================================
