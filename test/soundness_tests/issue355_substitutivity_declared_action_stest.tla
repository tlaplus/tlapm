---- MODULE issue355_substitutivity_declared_action_stest ----

\* Take A(y) == y' = 0, with x = 1 and x' = 0.
\* The assumption A(x) holds, but the conclusion A(1) requires 1 = 0.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)

THEOREM ASSUME NEW ACTION A(_), x = 1, Ap(LAMBDA y : A(y), x)
                          PROVE  Ap(LAMBDA y : A(y), 1)
<1> HIDE DEF Ap
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
