------------- MODULE levelcomparison_assumptions_both_test -------------
EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c, c = 0, c = 1 PROVE c = 1,
           NEW d,
           d = 0,
           d = 1
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
