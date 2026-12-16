---- MODULE issue310_mixed_arity_renamed_smt_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z) == \E k \in D : w = <<k, z>>
Q    == \E k \in D : w = <<k, k>>

\* Only P(c) depends on the outer c. Its distinct name avoids the collision
\* while keeping both arities in the same obligation.
THEOREM ASSUME NEW c \in D, []Q \/ [](P(c)), ~[]Q PROVE [](P(c))
BY SMT DEF P, Q

================================================================
stderr: status:proved
stderr: prover:smt
nostderr: status:failed
nostderr: ending abnormally
