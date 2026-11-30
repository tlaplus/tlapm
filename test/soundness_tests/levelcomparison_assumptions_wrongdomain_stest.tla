---------- MODULE levelcomparison_assumptions_wrongdomain_stest ----------

\* The cited sequent assumes membership in {1}. The target's d is 0.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c \in {1}
           PROVE c = 1,
           NEW d \in {0}
    PROVE d = 1
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
