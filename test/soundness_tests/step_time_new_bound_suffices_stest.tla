------------- MODULE step_time_new_bound_suffices_stest --------------

\* The theorem is false: the state-dependent bound holds only initially.

EXTENDS TLAPS

VARIABLE x

\* SUFFICES introduces the bound into the following sibling steps.
THEOREM \A c \in {x}: [](c = x)
<1> SUFFICES ASSUME NEW c \in {x} PROVE [](c = x)
    BY SMT
<1>1. c = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/new
