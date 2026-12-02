---- MODULE issue355_substitutivity_argument_order_test ----

\* A(p, q) == p' = q is substitutive in q. B forwards both arguments,
\* so B(1, x) and B(1, 1) match under x = 1. The first argument
\* stays non-substitutive.

EXTENDS Naturals, TLAPS

VARIABLE x

A(p, q) == p' = q
B(u, v) == A(u, v)

THEOREM ASSUME x = 1, B(1, x) PROVE B(1, 1)
<1> HIDE DEF A, B
<1> QED OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
