---- MODULE issue355_substitutivity_second_parameter_stest ----

\* Let x be 1 initially and then 0 forever. L(0) is TRUE and T(x)
\* is [](x = x), so the assumptions hold. The conclusion requires
\* T(1), or [](x = 1), which fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
T(y) == [](x = y)
L(y) == y + 1 = 1
Mix(F(_), G(_), a) == Ap(G, a) /\ F(0)

THEOREM ASSUME x = 1, Mix(L, T, x) PROVE Mix(L, T, 1)
<1> HIDE DEF Mix, Ap, T, L
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
