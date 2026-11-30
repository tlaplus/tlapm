------------- MODULE new_bound_time_mixed_test --------------

\* The first bound is state-dependent, but the second is constant: b = a
\* holds always even when a = x holds only in the initial state.

EXTENDS TLAPS

VARIABLE x

THEOREM
  ASSUME NEW a \in {x},
         NEW b \in {a}
  PROVE [](b \in {a})
BY PTL

============================================================
