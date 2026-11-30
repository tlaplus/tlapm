------------- MODULE new_bound_time_unbounded_step_test --------------

\* Unbounded NEW introduces no assumption restricting necessitation.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW c PROVE [](x = x)
<1>1. x = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
