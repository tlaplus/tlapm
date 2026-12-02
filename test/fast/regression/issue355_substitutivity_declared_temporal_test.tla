---- MODULE issue355_substitutivity_declared_temporal_test ----

\* A declared temporal operator is not substitutive in a variable, but
\* a constant argument is. c = 1 rewrites D(c) to D(1).

EXTENDS Naturals, TLAPS

THEOREM ASSUME NEW CONSTANT c, NEW TEMPORAL T(_), c = 1
PROVE  LET D(u) == T(u) IN D(c) => D(1)
<1> QED OBVIOUS

=============================================================================
