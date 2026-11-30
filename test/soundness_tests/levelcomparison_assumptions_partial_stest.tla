------------- MODULE levelcomparison_assumptions_partial_stest --------------

\* d = 2 is the assumption c = 2 with c renamed to d.  It is not the
\* assumption c = 1.  The theorem is false: d is 2, so it is not 1.

EXTENDS TLAPS

LEMMA L == ASSUME NEW c, c = 1, c = 2 PROVE c = 1
OBVIOUS

THEOREM ASSUME NEW d, d = 2 PROVE d = 1
BY L, LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
