------------- MODULE new_bound_time_state_now_test --------------

\* A state bound still permits using a derived fact at the current state.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW c \in {x} PROVE c = x
<1>1. c = x
    BY SMT
<1> QED
    BY <1>1, SMT

============================================================
