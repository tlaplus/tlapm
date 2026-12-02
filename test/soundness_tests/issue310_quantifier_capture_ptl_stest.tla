---- MODULE issue310_quantifier_capture_ptl_stest ----

EXTENDS TLAPS

CONSTANT S
VARIABLE v

Repeated == \E k \in S : v = <<k, k>>
WithOuter(z) == \E k \in S : v = <<k, z>>

\* Let S = {1}, take the outer k = 2, and keep v = <<1, 1>>.
\* The witness 1 establishes Repeated in every state. WithOuter(2)
\* requires a second component of 2, so it never holds.
THEOREM ASSUME NEW k
        PROVE []Repeated => <>WithOuter(k)
BY PTL DEF Repeated, WithOuter

(*-------------------------- TLC counterexample ---------------------------*)

Init == v = <<1, 1>>
Next == UNCHANGED v
Check == []Repeated => <>WithOuter(2)

================================================================

---- CONFIG issue310_quantifier_capture_ptl_stest ----
CONSTANT S = {1}
INIT Init
NEXT Next
PROPERTY Check

================================================================
known: https://github.com/tlaplus/tlapm/issues/310
