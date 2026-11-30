-------- MODULE levelcomparison_assumptions_domain_dependent_stest --------

\* The consequent maps a to b, so discharging c's bound requires
\* d \in {b}. The target gives d \in {e}, and e and b can differ.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME NEW a, NEW c \in {a}
           PROVE c = a,
           NEW b, NEW e, NEW d \in {e}
    PROVE d = b
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
