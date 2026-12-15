---- MODULE issue355_substitutivity_applied_lambda_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

T(y) == [](x = y)
Relay(F(_), a) == (LAMBDA y : F(y))(a)

THEOREM ASSUME x = 1, Relay(T, x) PROVE Relay(T, 1)
<1> HIDE DEF Relay, T
<1> QED OBVIOUS

=============================================================================
sany-rejects: Encountered \"LAMBDA\" at line 11, column 20
