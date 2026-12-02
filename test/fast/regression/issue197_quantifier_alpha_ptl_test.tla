---- MODULE issue197_quantifier_alpha_ptl_test ----

EXTENDS TLAPS

CONSTANT S
VARIABLE v

\* The two existential predicates differ only in their bound names.
THEOREM [](\E i \in S : v = <<i, i>>) => <>(\E k \in S : v = <<k, k>>)
BY PTL

================================================================
stderr: status:proved
stderr: prover:ls4
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/197
