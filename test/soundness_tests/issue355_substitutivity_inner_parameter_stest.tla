---- MODULE issue355_substitutivity_inner_parameter_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

T(y) == [](x = y)
Two(P(_), Q(_), a) == Q(P(a))

THEOREM ASSUME x = 1, Two(T, LAMBDA b : b, x) PROVE Two(T, LAMBDA b : b, 1)
<1> HIDE DEF Two, T
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
