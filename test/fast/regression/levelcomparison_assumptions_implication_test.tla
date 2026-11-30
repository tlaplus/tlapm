--------- MODULE levelcomparison_assumptions_implication_test ---------
EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c PROVE c = 1 => c = 1,
           NEW d
    PROVE d = 1 => d = 1
BY LevelComparison

============================================================
