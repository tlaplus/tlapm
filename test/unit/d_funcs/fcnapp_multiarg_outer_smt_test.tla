---- MODULE fcnapp_multiarg_outer_smt_test ----

\* A multi-argument function constructor whose body refers to a constant
\* declared outside it.

EXTENDS TLAPS

THEOREM ASSUME NEW k PROVE [x \in {1}, c \in {4} |-> k][1, 4] = k
BY SMT

====
