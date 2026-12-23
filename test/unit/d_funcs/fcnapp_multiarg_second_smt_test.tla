---- MODULE fcnapp_multiarg_second_smt_test ----

\* The second bound of a multi-argument function constructor.

EXTENDS TLAPS

THEOREM [x \in {1}, c \in {4} |-> c][1, 4] = 4
BY SMT

====
known: (no issue filed yet) multi-argument function application
