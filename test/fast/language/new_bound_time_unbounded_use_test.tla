------------- MODULE new_bound_time_unbounded_use_test --------------

\* USE also permits necessitation under an unbounded NEW.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW c PROVE [](x = x)
<1> USE x = x
<1> QED
    BY PTL

============================================================
