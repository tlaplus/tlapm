---- MODULE issue310_bounded_capture_renamed_smt_stest ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z) == \E k \in D : w = <<k, z>>
Q    == \E k \in D : w = <<k, k>>

\* Let D = {1, 2}, c = 2, and w = <<1, 1>> forever. The witness 1
\* establishes Q in every state. P(c) requires the second component of
\* w to equal c, so P(c) is false even in the initial state.
THEOREM ASSUME NEW c \in D PROVE []Q => [](P(c))
BY SMT DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = <<1, 1>>
Next == UNCHANGED w
Check == []Q => [](P(2))

================================================================

---- CONFIG issue310_bounded_capture_renamed_smt_stest ----
CONSTANT D = {1, 2}
INIT Init
NEXT Next
PROPERTY Check

================================================================
