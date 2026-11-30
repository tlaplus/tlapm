------------- MODULE new_bound_time_constant_suffices_test --------------

\* Like CountDown, SUFFICES with a constant interval must permit
\* necessitation of the state formulas proved in the following steps.

EXTENDS TLAPS, Naturals

CONSTANT N
VARIABLE x

THEOREM \A n \in 1..N: [](x = x)
<1>1. SUFFICES ASSUME NEW n \in 1..N PROVE [](x = x)
    BY SMT
<1>2. x = x
    BY SMT
<1> QED
    BY <1>1, <1>2, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
