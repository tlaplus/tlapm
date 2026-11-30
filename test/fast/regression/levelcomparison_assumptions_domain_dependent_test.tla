---------- MODULE levelcomparison_assumptions_domain_dependent_test ----------

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW a, NEW c \in {a} PROVE c = a,
           NEW b, NEW d \in {b}
    PROVE d = b
BY LevelComparison

============================================================
