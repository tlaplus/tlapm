------------- MODULE new_bound_time_constant_assume_test --------------

\* Like the induction steps in EWD840, a nested ASSUME with a constant
\* domain must permit necessitation of the state formulas proved inside it.

EXTENDS TLAPS, Naturals

VARIABLE x

THEOREM \A n \in Nat: [](x = x)
<1>1. ASSUME NEW n \in Nat PROVE [](x = x)
    <2>1. x = x
        BY SMT
    <2> QED
        BY <2>1, PTL
<1> QED
    BY <1>1, SMT

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
