------------- MODULE new_bound_time_constant_multi_step_test --------------

\* Each domain must be checked in its preceding context: {b} refers to
\* the earlier rigid name, while the outer constant k precedes VARIABLE x.

EXTENDS TLAPS

CONSTANT k
VARIABLE x

THEOREM ASSUME NEW b \in {k}, NEW c \in {b} PROVE [](x = x)
<1>1. x = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
