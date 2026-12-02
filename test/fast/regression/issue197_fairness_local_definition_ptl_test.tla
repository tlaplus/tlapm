---- MODULE issue197_fairness_local_definition_ptl_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197
CONSTANT S
VARIABLE x

A(m, n) == TRUE

THEOREM [](\A m, n \in S : WF_x(A(m, n))) => \A u, v \in S : WF_x(A(u, v))
<1> DEFINE Fair == \A m, n \in S : WF_x(A(m, n))
<1>1. []Fair => Fair
      BY PTL
<1> QED BY <1>1

================================================================
stderr: status:proved
stderr: prover:ls4
nostderr: status:failed
nostderr: ending abnormally
stderr: All [0-9]+ obligations proved
