---- MODULE issue355_substitutivity_higher_order_stest ----

\* Let x be 1 initially and then 0 forever. The assumption x = 1 holds,
\* but the conclusion [](x = 1) fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

H(G(_), a) == G(a)
Outer(K(_, _), a) == K(LAMBDA y : [](x = y), a)

LEMMA Refl == [](x = x)
<1>1. x = x  OBVIOUS
<1> QED BY <1>1, PTL

THEOREM NestedHigherOrder ==
  ASSUME x = 1
  PROVE  [](x = 1)
<1>1. Outer(H, x)  BY Refl DEF Outer, H
<1>2. Outer(H, 1)
  <2> HIDE DEF Outer, H
  <2> QED BY <1>1
<1> QED BY <1>2 DEF Outer, H

=============================================================================
sany-rejects: LAMBDA expression used where an expression is required.
