-------- MODULE issue310_forall_capture_ptl_stest --------
EXTENDS TLAPS

VARIABLE w

P(z, u) == \A k \in w : z = u
Q(u)    == \A k \in w : k = u

\* With outer k = 1 and w = {1, 2} forever, P(k, k) always holds,
\* while Q(k) never holds. The two predicates print identically.
THEOREM ASSUME NEW k PROVE [](P(k, k)) => [](Q(k))
BY PTL DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1, 2}
Next == UNCHANGED w
Check == [](P(1, 1)) => [](Q(1))

=================================================================

---- CONFIG issue310_forall_capture_ptl_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
