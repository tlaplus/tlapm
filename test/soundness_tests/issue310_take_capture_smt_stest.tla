---- MODULE issue310_take_capture_smt_stest ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z, u) == \E k \in D : w = <<z, u>>
Q(u)    == \E k \in D : w = <<k, u>>

\* Take k = 2, set D = {1, 2}, and keep w = <<1, 2>>. The inner
\* witness 1 establishes Q(2) in every state. P(2, 2) requires
\* w = <<2, 2>>, so this k refutes the universal implication.
THEOREM TakeCapture == \A k : [](Q(k)) => [](P(k, k))
<1> TAKE k
<1> QED BY SMT DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = <<1, 2>>
Next == UNCHANGED w
Check == TakeCapture!(2)

================================================================

---- CONFIG issue310_take_capture_smt_stest ----
CONSTANT D = {1, 2}
INIT Init
NEXT Next
PROPERTY Check

================================================================
known: https://github.com/tlaplus/tlapm/issues/310
