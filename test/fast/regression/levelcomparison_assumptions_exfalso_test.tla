----------- MODULE levelcomparison_assumptions_exfalso_test ------------
EXTENDS TLAPS

THEOREM
    ASSUME ASSUME FALSE PROVE FALSE,
           FALSE
    PROVE FALSE
BY LevelComparison

============================================================
