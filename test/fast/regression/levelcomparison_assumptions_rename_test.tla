------------ MODULE levelcomparison_assumptions_rename_test ------------

\* d = 1 is the assumption c = 1 with c renamed to d.  The theorem
\* is valid.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c, c = 1 PROVE c = 1,
           NEW d,
           d = 1
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
