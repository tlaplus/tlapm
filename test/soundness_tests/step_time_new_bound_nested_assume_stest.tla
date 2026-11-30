------------- MODULE step_time_new_bound_nested_assume_stest --------------

\* The theorem is false: the state-dependent bound holds only initially.

EXTENDS TLAPS

VARIABLE x

\* A nested ASSUME must also lower the time of its derived steps.
THEOREM \A c \in {x}: [](c = x)
<1>1. ASSUME NEW c \in {x} PROVE [](c = x)
    <2>1. c = x
        BY SMT
    <2> QED
        BY <2>1, PTL
<1> QED
    BY <1>1, SMT

============================================================
known: https://github.com/tlaplus/tlapm/issues/new
