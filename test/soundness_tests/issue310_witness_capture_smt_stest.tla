---- MODULE issue310_witness_capture_smt_stest ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/310
CONSTANT D
VARIABLE w

P(z, u) == \E k \in D : w = <<z, u>>
Q(u)    == \E k \in D : w = <<k, u>>

Target(z, u) == z = u /\ [](P(z, u))

\* Let D = {1, 2}, take k = 2, and keep w = <<1, 2>>. The inner
\* witness 1 establishes Q(2) in every state. Target(z, 2) forces
\* z = 2, and P(2, 2) requires w = <<2, 2>>, so no witness satisfies Target.
THEOREM ASSUME NEW k \in D, [](Q(k))
        PROVE  \E z : Target(z, k)
<1> WITNESS k
<1> QED BY SMT DEF Target, P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = <<1, 2>>
Next == UNCHANGED w
\* Target(z, 2) requires z = 2, the only possible witness.
Check == [](Q(2)) => Target(2, 2)

================================================================

---- CONFIG issue310_witness_capture_smt_stest ----
CONSTANT D = {1, 2}
INIT Init
NEXT Next
PROPERTY Check

================================================================
known: https://github.com/tlaplus/tlapm/issues/310
