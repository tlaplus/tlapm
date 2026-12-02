-------- MODULE issue310_operator_coalescing_eventually_capture_stest --------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>

\* A second temporal operator, with both negated predicates false initially.
\* For k = 2, start at <<2, 2>> then stay at <<1, 2>>: ~P eventually holds,
\* whereas ~Q never does.
EventuallyNot(A) == <>~A

THEOREM EventuallyCapture ==
        ASSUME NEW k, w = <<k, k>>, EventuallyNot(P(k, k))
        PROVE EventuallyNot(Q(k))
BY SMT DEF P, Q

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
