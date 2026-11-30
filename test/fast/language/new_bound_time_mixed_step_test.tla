------------- MODULE new_bound_time_mixed_step_test --------------

\* A derived step must retain the invariant relation between rigid names.

EXTENDS TLAPS

VARIABLE x

THEOREM
  ASSUME NEW a \in {x},
         NEW b \in {a}
  PROVE [](b = a)
<1>1. [](b = a)
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
