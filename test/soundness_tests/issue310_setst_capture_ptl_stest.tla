------------- MODULE issue310_setst_capture_ptl_stest --------------

\* The theorem is false for k = 1 and w = {1, 2} forever.  P(k, k)
\* selects only 1 from w, while Q(k) selects all of w, which is not {1}.

EXTENDS TLAPS

VARIABLE w

P(z, u) == {k \in w : k = z} = {u}
Q(u)    == {k \in w : k = k} = {u}

THEOREM ASSUME NEW k PROVE [](P(k, k)) => [](Q(k))
BY PTL DEF P, Q

(*-------------------------- TLC counterexample ---------------------------*)

Init == w = {1, 2}
Next == UNCHANGED w
Check == [](P(1, 1)) => [](Q(1))

===============================================================

---- CONFIG issue310_setst_capture_ptl_stest ----
INIT Init
NEXT Next
PROPERTY Check

===============================================================
known: https://github.com/tlaplus/tlapm/issues/310
