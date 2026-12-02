-------- MODULE issue310_operator_coalescing_choose_capture_stest --------

EXTENDS TLAPS

VARIABLE w

Always(A) == []A

\* CHOOSE: initially w = {k}, so both predicates hold. Later let w = {1, 2}
\* and choose outer k as the element CHOOSE does not select from {1, 2}.
PChoose(z, u) == (CHOOSE k \in w : k = z) = u
QChoose(u)    == (CHOOSE k \in w : k = k) = u

THEOREM ChooseCapture ==
        ASSUME NEW k, w = {k}, Always(PChoose(k, k))
        PROVE Always(QChoose(k))
BY SMT DEF PChoose, QChoose

(*-------------------------- TLC counterexample ---------------------------*)

Other == CHOOSE a \in {1, 2} : a # (CHOOSE b \in {1, 2} : TRUE)
Init == w = {Other}
Next == w' = {1, 2}
Check == Init /\ Always(PChoose(Other, Other)) => Always(QChoose(Other))

=================================================================

---- CONFIG issue310_operator_coalescing_choose_capture_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
