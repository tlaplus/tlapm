---------- MODULE levelcomparison_assumptions_discharge_test -----------
EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c, c = 1 PROVE c = 1,
           NEW c,
           c = 1
    PROVE c = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
