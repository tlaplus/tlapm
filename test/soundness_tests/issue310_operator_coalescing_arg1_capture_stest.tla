-------- MODULE issue310_operator_coalescing_arg1_capture_stest --------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>
AlwaysLeft(A, B) == []A /\ B

\* Mix substitutive and non-substitutive argument positions.
\* For k = 2, start at <<2, 2>>, then stay at <<1, 2>>.
\* Q holds forever, while P fails after the initial state.
THEOREM FirstArgumentCapture ==
        ASSUME NEW k, w = <<k, k>>, AlwaysLeft(Q(k), TRUE)
        PROVE AlwaysLeft(P(k, k), TRUE)
BY SMT DEF P, Q

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
