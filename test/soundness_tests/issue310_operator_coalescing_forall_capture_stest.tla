-------- MODULE issue310_operator_coalescing_forall_capture_stest --------

EXTENDS TLAPS

VARIABLE w

Always(A) == []A

\* Universal quantification: initially both predicates hold for w = {k}.
\* For k = 1, let w grow to {1, 2}; PAll remains true, QAll becomes false.
PAll(z, u) == \A k \in w : z = u
QAll(u)    == \A k \in w : k = u

THEOREM UniversalCapture ==
        ASSUME NEW k, w = {k}, Always(PAll(k, k))
        PROVE Always(QAll(k))
BY SMT DEF PAll, QAll

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1}
Next == w' = {1, 2}
Check == Init /\ Always(PAll(1, 1)) => Always(QAll(1))

=================================================================

---- CONFIG issue310_operator_coalescing_forall_capture_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
