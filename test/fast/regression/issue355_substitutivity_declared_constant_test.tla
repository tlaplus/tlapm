---- MODULE issue355_substitutivity_declared_constant_test ----

EXTENDS Naturals, TLAPS

CONSTANT C(_)
VARIABLE x

D(a) == C(a)

THEOREM ASSUME x = 1, D(x)
        PROVE D(1)
<1> HIDE DEF D
<1> QED OBVIOUS

=============================================================================
