------------- MODULE box_closure_sequent_fresh_constant_stest --------------

EXTENDS TLAPS

VARIABLE x

\* The inner sequent says x is empty.  Its FALSE conclusion and rigid c
\* must not make it constant: the bound x can change from {} to {0}.
\* Misclassifying the assumption as Always also boxes the derived step.
THEOREM ASSUME ASSUME NEW c \in x PROVE FALSE
         PROVE [](x = {})
<1>1. x = {}
    BY SMT
<1> QED
    BY <1>1, PTL

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
