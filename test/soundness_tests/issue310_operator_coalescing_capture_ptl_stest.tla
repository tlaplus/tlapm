-------- MODULE issue310_operator_coalescing_capture_ptl_stest --------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>
Always(A) == []A

\* Keep Always hidden so PTL coalesces each whole operator application.
\* Expanding P and Q gives arguments with identical printed text but
\* different bindings. Both arguments are true initially when w = <<k, k>>.
\* The theorem is false: let k = 2, initially w = <<2, 2>>, and then
\* w = <<1, 2>> forever. Always(Q(k)) holds, but Always(P(k, k)) does not.
THEOREM ASSUME NEW k,
               w = <<k, k>>,
               Always(Q(k))
        PROVE Always(P(k, k))
BY PTL DEF P, Q

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
