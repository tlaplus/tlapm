-------- MODULE issue310_operator_coalescing_setst_capture_stest --------

EXTENDS TLAPS

VARIABLE w

Always(A) == []A

\* Initially w = {k}; for k = 1, later w = {1, 2}.
\* The filtered set remains {1}, while the unfiltered set becomes {1, 2}.
PSetSt(z, u) == {k \in w : k = z} = {u}
QSetSt(u)    == {k \in w : k = k} = {u}

THEOREM SetStCapture ==
        ASSUME NEW k, w = {k}, Always(PSetSt(k, k))
        PROVE Always(QSetSt(k))
BY SMT DEF PSetSt, QSetSt

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1}
Next == w' = {1, 2}
Check == Init /\ Always(PSetSt(1, 1)) => Always(QSetSt(1))

=================================================================

---- CONFIG issue310_operator_coalescing_setst_capture_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
