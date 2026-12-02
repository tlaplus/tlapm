-------- MODULE issue310_operator_coalescing_fcn_capture_stest --------

EXTENDS TLAPS

VARIABLE w

Always(A) == []A

\* Function constructors: the constant and identity functions agree on {k}.
\* With k = 1 and later w = {1, 2}, only the constant-function equality holds.
PFunction(z, u) == [k \in w |-> z] = [v \in w |-> u]
QFunction(u)    == [k \in w |-> k] = [v \in w |-> u]

THEOREM FunctionCapture ==
        ASSUME NEW k, w = {k}, Always(PFunction(k, k))
        PROVE Always(QFunction(k))
BY SMT DEF PFunction, QFunction

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1}
Next == w' = {1, 2}
Check == Init /\ Always(PFunction(1, 1)) => Always(QFunction(1))

=================================================================

---- CONFIG issue310_operator_coalescing_fcn_capture_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
