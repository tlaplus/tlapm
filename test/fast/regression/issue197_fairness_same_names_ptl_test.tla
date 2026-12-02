---- MODULE issue197_fairness_same_names_ptl_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197
CONSTANT S
VARIABLE x

A(m, n) == TRUE

THEOREM [](\A m, n \in S : WF_x(A(m, n))) => \A m, n \in S : WF_x(A(m, n))
BY PTL

================================================================
stderr: status:proved
stderr: prover:ls4
nostderr: status:failed
nostderr: ending abnormally
