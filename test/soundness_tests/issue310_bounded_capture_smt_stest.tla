---- MODULE issue310_bounded_capture_smt_stest ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z) == \E k \in D : w = <<k, z>>
Q    == \E k \in D : w = <<k, k>>

\* Let D = {1, 2}, take the outer k = 2, and keep w = <<1, 1>>.
\* In every state the inner witness 1 establishes Q. In P(k) the
\* second component must equal the outer k, so P(2) is always false.
THEOREM ASSUME NEW k \in D PROVE []Q => [](P(k))
BY SMT DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = <<1, 1>>
Next == UNCHANGED w
Check == []Q => [](P(2))

================================================================

---- CONFIG issue310_bounded_capture_smt_stest ----
CONSTANT D = {1, 2}
INIT Init
NEXT Next
PROPERTY Check

================================================================
