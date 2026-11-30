---------- MODULE levelcomparison_assumptions_quantifier_test ----------

\* The cited quantifier is \A.  \E does not match it.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c PROVE \A x : x = c,
           NEW d
    PROVE \E x : x = d
BY LevelComparison

============================================================
stderr: obligations failed
