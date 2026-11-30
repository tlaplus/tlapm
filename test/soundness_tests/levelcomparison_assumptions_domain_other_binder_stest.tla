-------- MODULE levelcomparison_assumptions_domain_other_binder_stest --------

\* The target supplies membership in {1} for e. The goal uses d, which
\* can have any value.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c \in {1}
           PROVE c = 1,
           NEW e \in {1}, NEW d
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
