---- MODULE issue355_substitutivity_declared_action_direct_stest ----

\* A may be y' = 0. With x = 1 and x' = 0, A(x) holds and A(1) is 1' = 0.
\* D applies the declared action directly, so x = 1 must
\* not yield D(x) => D(1).

EXTENDS Naturals, TLAPS

VARIABLE x

THEOREM ASSUME NEW ACTION A(_), x = 1
PROVE  LET D(u) == A(u) IN D(x) => D(1)
<1> QED OBVIOUS

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/355
