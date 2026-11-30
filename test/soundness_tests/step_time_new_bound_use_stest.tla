------------- MODULE step_time_new_bound_use_stest --------------

\* The theorem is false: the state-dependent bound holds only initially.

EXTENDS TLAPS

VARIABLE x

\* An expression added by USE gets the time of the enclosing scope too.
THEOREM ASSUME NEW c \in {x} PROVE [](c = x)
<1> USE c = x
<1> QED
    BY PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/new
