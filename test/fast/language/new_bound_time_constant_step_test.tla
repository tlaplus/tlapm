------------- MODULE new_bound_time_constant_step_test --------------

\* A constant bound permits necessitation of a derived step.
\* Conservatively treating every bounded NEW as Now would reject this proof.

EXTENDS TLAPS

CONSTANT k
VARIABLE x

THEOREM ASSUME NEW c \in {k} PROVE [](x = x)
<1>1. x = x
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
