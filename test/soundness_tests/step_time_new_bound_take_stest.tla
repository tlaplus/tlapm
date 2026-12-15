------------- MODULE step_time_new_bound_take_stest --------------

\* The theorem is false: the state-dependent bound holds only initially.

EXTENDS TLAPS

VARIABLE x

\* TAKE is simplified to SUFFICES with a bounded NEW declaration.
THEOREM \A c \in {x}: [](c = x)
<1> TAKE c \in {x}
<1>1. c = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
sany-rejects: Non-constant TAKE, WITNESS, or HAVE for temporal goal.
