------------- MODULE levelcomparison_assumptions_wrongfact_stest ------------
EXTENDS TLAPS

LEMMA L == ASSUME NEW c, c = 1 PROVE c = 1
OBVIOUS

THEOREM ASSUME NEW d, d = 0 PROVE d = 1
BY L, LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
