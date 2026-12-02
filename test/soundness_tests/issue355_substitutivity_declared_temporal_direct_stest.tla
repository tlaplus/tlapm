---- MODULE issue355_substitutivity_declared_temporal_direct_stest ----

\* T may be [](x = y). T(x) is [](x = x), but T(1) fails once x leaves 1.
\* D applies the declared temporal operator directly, so x = 1 must
\* not yield D(x) => D(1).

EXTENDS Naturals, TLAPS

VARIABLE x

THEOREM ASSUME NEW TEMPORAL T(_), x = 1
PROVE  LET D(u) == T(u) IN D(x) => D(1)
<1> QED OBVIOUS

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/355
