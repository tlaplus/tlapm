---- MODULE issue355_substitutivity_declared_temporal_stest ----

\* Take T(y) == [](x = y), with x initially 1 and then 0 forever.
\* The assumption T(x) is [](x = x), but the conclusion T(1) fails.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)

THEOREM ASSUME NEW TEMPORAL T(_), x = 1, Ap(LAMBDA y : T(y), x)
                            PROVE  Ap(LAMBDA y : T(y), 1)
<1> HIDE DEF Ap
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
