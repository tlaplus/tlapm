---- MODULE issue355_substitutivity_exists_flex_stest ----

\* Take S = {1}, with x initially 1 and then 0 forever.
\* The premise x \in S holds initially, but the only possible witness t = 1
\* makes the conclusion [](x = 1), which fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

CONSTANT S
Ap(F(_), a) == F(a)
LEMMA ApXX == Ap(LAMBDA y : [](x = y), x)
<1>1. x = x OBVIOUS
<1> QED BY <1>1, PTL DEF Ap

THEOREM x \in S => \E t \in S : Ap(LAMBDA y : [](x = y), t)
<1> HIDE DEF Ap
<1> QED BY ApXX

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
