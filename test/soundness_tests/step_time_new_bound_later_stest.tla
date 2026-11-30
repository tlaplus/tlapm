------------- MODULE step_time_new_bound_later_stest --------------

\* A constant first domain must not hide a later state-dependent domain.
\* The theorem is false when x changes after the initial state.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW b \in {0}, NEW c \in {x} PROVE [](c = x)
<1>1. c = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
