---- MODULE issue197_fairness_renamed_ptl_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197
CONSTANT S
VARIABLE x

A(m, n) == TRUE

THEOREM [](\A m, n \in S : WF_x(A(m, n))) => \A u, v \in S : WF_x(A(u, v))
BY PTL

================================================================
stderr: status:proved
stderr: prover:ls4
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/197
