---- MODULE issue355_substitutivity_direct_modal_lambda_stest ----

\* Let x be 1 initially and then 0 forever. D(1) holds, but D(x) does not.

EXTENDS Naturals, TLAPS

VARIABLE x

D(a) == (LAMBDA y : [](y = 1))(a)

THEOREM ASSUME x = 1, D(1)
        PROVE D(x)
<1> HIDE DEF D
<1> QED OBVIOUS

=============================================================================
sany-rejects: Encountered \"LAMBDA\" at line 9, column 10
