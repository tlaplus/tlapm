---- MODULE issue355_substitutivity_outer_parameter_stest ----

\* Let x be 1 initially and then 0 forever. The assumptions hold because
\* T(x) is [](x = x), but the conclusion requires T(1), or [](x = 1).

EXTENDS Naturals, TLAPS

VARIABLE x

T(y) == [](x = y)
Id(y) == y
Two(P(_), Q(_), a) == Q(P(a))

THEOREM ASSUME x = 1, Two(Id, T, x) PROVE Two(Id, T, 1)
<1> HIDE DEF Two, T, Id
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
