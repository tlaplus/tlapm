---------- MODULE levelcomparison_assumptions_domain_stest ----------

\* NEW c \in {1} proves c = 1.  An unbounded d does not: d need not
\* be 1.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c \in {1}
                  PROVE c = 1,
           NEW d
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
