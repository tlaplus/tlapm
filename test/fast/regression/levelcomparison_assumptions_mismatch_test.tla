----------- MODULE levelcomparison_assumptions_mismatch_test -----------

\* The consequent is c = 1.  The goal d = 2 does not match it.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c, c = 1 PROVE c = 1,
           NEW d,
           d = 1
    PROVE d = 2
BY LevelComparison

============================================================
stderr: obligations failed
