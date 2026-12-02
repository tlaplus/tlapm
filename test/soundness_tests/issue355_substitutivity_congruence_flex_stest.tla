---- MODULE issue355_substitutivity_congruence_flex_stest ----

\* Let x be 1 initially and then 0 forever. The assumption x = 1 holds,
\* but the conclusion expands to [](x = 1), which fails in later states.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap
LEMMA ApX == ASSUME NEW F(_) PROVE Ap(F, x) <=> F(x)
BY DEF Ap
LEMMA ApXX == Ap(LAMBDA y : [](x = y), x)
<1>1. x = x OBVIOUS
<1> QED BY <1>1, PTL DEF Ap

THEOREM ASSUME x = 1 PROVE Ap(LAMBDA y : [](x = y), 1)
<1> HIDE DEF Ap
<1> QED BY ApXX, ApDef, ApX

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/355
