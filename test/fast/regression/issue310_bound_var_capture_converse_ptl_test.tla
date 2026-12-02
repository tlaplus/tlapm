---------- MODULE issue310_bound_var_capture_converse_ptl_test ----------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>

\* Whenever P(k, k) holds, the outer k is a witness for Q(k).
\* This is the valid converse of the PTL binding-capture counterexample.
THEOREM ASSUME NEW k PROVE [](P(k, k)) => [](Q(k))
BY PTL DEF P, Q

====================================================================
stderr: status:failed
stderr: prover:ls4
stderr: reason:false
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/310
