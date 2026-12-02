---- MODULE issue355_substitutivity_argument_order_stest ----

\* Take x = 1 and x' = 0. B(1, 1) holds because 1' = 1,
\* but the conclusion B(x, 1) requires x' = 1.

EXTENDS Naturals, TLAPS

VARIABLE x

A(p, q) == p' = q
B(u, v) == A(u, v)
LEMMA B11 == B(1, 1)
BY DEF A, B

THEOREM ASSUME x = 1 PROVE B(x, 1)
<1> HIDE DEF A, B
<1> QED BY B11

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
