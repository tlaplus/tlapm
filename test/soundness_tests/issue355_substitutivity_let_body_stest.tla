---- MODULE issue355_substitutivity_let_body_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

T(y) == [](x = y)
Cap(F(_), a) == LET In(b) == F(a) IN In(0)

THEOREM ASSUME x = 1, Cap(T, x) PROVE Cap(T, 1)
<1> HIDE DEF Cap, T
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
