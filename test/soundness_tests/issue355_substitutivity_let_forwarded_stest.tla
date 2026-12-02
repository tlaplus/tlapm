---- MODULE issue355_substitutivity_let_forwarded_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
T(y) == [](x = y)
Fw(F(_), a) == Ap(F, a)
Deep(F(_), a) == LET In(b) == Fw(F, b) IN In(a)

THEOREM ASSUME x = 1, Deep(T, x) PROVE Deep(T, 1)
<1> HIDE DEF Deep, Fw, Ap, T
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
