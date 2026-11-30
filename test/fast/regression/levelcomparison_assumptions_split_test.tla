------------- MODULE levelcomparison_assumptions_split_test -------------

\* c occurs twice.  The two occurrences cannot be d and e.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c PROVE c = c,
           NEW d,
           NEW e
    PROVE d = e
BY LevelComparison

============================================================
stderr: obligations failed
