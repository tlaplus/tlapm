------------- MODULE new_bound_time_constant_take_test --------------

\* TAKE with a constant bound also permits necessitation.
\* Conservatively treating every bounded NEW as Now would reject this proof.

EXTENDS TLAPS

CONSTANT k
VARIABLE x

THEOREM \A c \in {k}: [](x = x)
<1> TAKE c \in {k}
<1>1. x = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
