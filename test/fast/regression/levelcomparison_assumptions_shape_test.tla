------------- MODULE levelcomparison_assumptions_shape_test -------------

\* The consequent is c = c.  A conjunction does not match it.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c PROVE c = c,
           NEW d
    PROVE d = d /\ d = d
BY LevelComparison

============================================================
stderr: obligations failed
