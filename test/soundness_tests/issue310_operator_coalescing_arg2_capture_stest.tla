-------- MODULE issue310_operator_coalescing_arg2_capture_stest --------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>
AlwaysRight(A, B) == A /\ []B

\* Mix substitutive and non-substitutive argument positions.
\* For k = 2, start at <<2, 2>>, then stay at <<1, 2>>.
\* Q holds forever, while P fails after the initial state.
THEOREM SecondArgumentCapture ==
        ASSUME NEW k, w = <<k, k>>, AlwaysRight(TRUE, Q(k))
        PROVE AlwaysRight(TRUE, P(k, k))
BY SMT DEF P, Q

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
