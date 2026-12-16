---- MODULE issue310_mixed_arity_smt_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z) == \E k \in D : w = <<k, z>>
Q    == \E k \in D : w = <<k, k>>

\* After expansion the boxed terms print alike, but only P(k)
\* depends on the outer k. Both arities occur in one valid obligation.
THEOREM ASSUME NEW k \in D, []Q \/ [](P(k)), ~[]Q PROVE [](P(k))
BY SMT DEF P, Q

================================================================
stderr: status:proved
stderr: prover:smt
nostderr: status:failed
nostderr: ending abnormally
stretch: 1
known: https://github.com/tlaplus/tlapm/issues/310
