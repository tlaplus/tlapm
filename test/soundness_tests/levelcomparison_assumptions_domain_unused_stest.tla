---------- MODULE levelcomparison_assumptions_domain_unused_stest ----------

\* The empty domain makes the cited sequent vacuously true even
\* though its consequent is FALSE and does not mention c.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW c \in {}
           PROVE FALSE
    PROVE FALSE
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
