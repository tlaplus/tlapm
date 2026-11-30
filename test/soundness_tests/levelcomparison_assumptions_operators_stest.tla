----------- MODULE levelcomparison_assumptions_operators_stest -----------

EXTENDS TLAPS

LEMMA L == ASSUME NEW c, NEW e, e = c PROVE e = c
OBVIOUS

THEOREM ASSUME NEW d, NEW f PROVE f = d
BY L, LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
