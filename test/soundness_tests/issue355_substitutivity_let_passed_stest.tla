---- MODULE issue355_substitutivity_let_passed_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
T(y) == [](x = y)
OuterLet(F(_), a) == LET In(b) == F(b) IN Ap(In, a)

THEOREM ASSUME x = 1, OuterLet(T, x) PROVE OuterLet(T, 1)
<1> HIDE DEF OuterLet, Ap, T
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
