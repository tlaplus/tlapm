---------- MODULE levelcomparison_assumptions_domain_alternate_witness_test ----------

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c \in {0}, NEW e, c = e PROVE e = 0,
           NEW d \in {0}, NEW g \in {0}, NEW f, g = f
    PROVE f = 0
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
