---- MODULE issue355_substitutivity_declared_state_direct_stest ----

\* S may be ENABLED (y' = 0). S(x) can hold while S(1) is FALSE.
\* D applies the declared state operator directly, so x = 1 must
\* not yield D(x) => D(1).

EXTENDS Naturals, TLAPS

VARIABLE x

THEOREM ASSUME NEW STATE S(_), x = 1
PROVE  LET D(u) == S(u) IN D(x) => D(1)
<1> QED OBVIOUS

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/355
