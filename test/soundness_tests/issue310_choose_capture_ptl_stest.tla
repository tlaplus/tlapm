------------- MODULE issue310_choose_capture_ptl_stest --------------

\* Let w = {1, 2} forever and let k be the element that CHOOSE does
\* not select from w.  P(k, k) selects k uniquely, while Q(k) selects
\* the other element, so the theorem is false.

EXTENDS TLAPS

VARIABLE w

P(z, u) == (CHOOSE k \in w : k = z) = u
Q(u)    == (CHOOSE k \in w : k = k) = u

THEOREM ASSUME NEW k PROVE [](P(k, k)) => [](Q(k))
BY PTL DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1, 2}
Next == UNCHANGED w
Check == \A a \in {1, 2} : [](P(a, a)) => [](Q(a))

=================================================================

---- CONFIG issue310_choose_capture_ptl_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
