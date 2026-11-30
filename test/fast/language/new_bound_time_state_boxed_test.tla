------------- MODULE new_bound_time_state_boxed_test --------------

\* An explicitly boxed conclusion remains usable under a state bound.

EXTENDS TLAPS

CONSTANT k
VARIABLE x

THEOREM
    ASSUME NEW c \in {x}, [](x = k) PROVE [](x = k) /\ c = x
<1>1. [](x = k)
    BY PTL
<1>2. c = x
    BY SMT
<1> QED
    BY <1>1, <1>2, PTL

============================================================
