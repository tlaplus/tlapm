------------- MODULE step_time_new_bound_dependent_stest --------------

\* The theorem is false: the state-dependent bound holds only initially.

EXTENDS TLAPS

VARIABLE x

\* A later constant bound does not make the earlier state bound invariant.
THEOREM
    ASSUME NEW c \in {x}, NEW d \in {c} PROVE [](d = x)
<1>1. d = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/new
