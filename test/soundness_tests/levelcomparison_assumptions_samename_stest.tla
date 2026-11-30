------------- MODULE levelcomparison_assumptions_samename_stest -------------
EXTENDS TLAPS

LEMMA L == ASSUME NEW c, c = 1 PROVE c = 1
OBVIOUS

THEOREM ASSUME NEW c PROVE c = 1
BY L, LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
