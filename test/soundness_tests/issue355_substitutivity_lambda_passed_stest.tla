---- MODULE issue355_substitutivity_lambda_passed_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
T(y) == [](x = y)
WrapLambda(F(_), a) == Ap(LAMBDA y : F(y), a)

THEOREM ASSUME x = 1, WrapLambda(T, x) PROVE WrapLambda(T, 1)
<1> HIDE DEF WrapLambda, Ap, T
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
