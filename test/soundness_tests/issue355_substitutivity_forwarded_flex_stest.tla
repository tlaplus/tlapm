---- MODULE issue355_substitutivity_forwarded_flex_stest ----

\* Let x be 1 initially and then 0 forever. The assumption x = 1 holds,
\* but the conclusion expands to [](x = 1), which fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
Wrap(F(_), a) == Ap(F, a)
LEMMA WrapDef == ASSUME NEW F(_), NEW a PROVE Wrap(F, a) <=> F(a)
BY DEF Wrap, Ap
LEMMA WrapX == ASSUME NEW F(_) PROVE Wrap(F, x) <=> F(x)
BY DEF Wrap, Ap
LEMMA WrapXX == Wrap(LAMBDA y : [](x = y), x)
<1>1. x = x OBVIOUS
<1> QED BY <1>1, PTL DEF Wrap, Ap

THEOREM ASSUME x = 1 PROVE Wrap(LAMBDA y : [](x = y), 1)
<1> HIDE DEF Wrap, Ap
<1> QED BY WrapXX, WrapDef, WrapX

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
