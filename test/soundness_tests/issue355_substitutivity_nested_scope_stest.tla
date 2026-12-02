---- MODULE issue355_substitutivity_nested_scope_stest ----

\* Let x be 1 initially and then 0 forever. D(1) is [](1 = 1),
\* but the conclusion D(x) is [](x = 1), which fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

E(v) == v = 1
D(u) == [](E(u))
LEMMA D1 == D(1)
<1>1. E(1) BY DEF E
<1> QED BY <1>1, PTL DEF D

THEOREM ASSUME x = 1 PROVE D(x)
<1> HIDE DEF D, E
<1> QED BY D1

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
