------------- MODULE box_closure_sequent_fresh_boxed_stest --------------

EXTENDS TLAPS

VARIABLES x, y

\* The boxed conclusion prevents the constant-expression shortcut, but
\* closure checking must still account for the implicit c \in x assumption.
\* The theorem is false when x is {} and then {0}, and y is always 1.
THEOREM ASSUME ASSUME NEW c \in x PROVE [](y = 0)
         PROVE [](x = {} \/ [](y = 0))
<1>1. x = {} \/ [](y = 0)
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
