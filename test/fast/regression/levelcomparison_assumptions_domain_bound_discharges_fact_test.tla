---------- MODULE levelcomparison_assumptions_domain_bound_discharges_fact_test ----------

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c, c \in {1} PROVE c = 1,
           NEW d \in {1}
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
