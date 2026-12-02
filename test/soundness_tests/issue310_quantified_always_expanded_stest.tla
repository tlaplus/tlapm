-------- MODULE issue310_quantified_always_expanded_stest --------

EXTENDS TLAPS

CONSTANTS first, second
VARIABLE x
Always(A) == []A

\* Take first = 1, second = 2, and x initially 0 and then 2 forever.
\* Always(x # a) holds for 1 and fails for 2. Expanding Always must
\* preserve the box around x # a.
THEOREM ~(first # second /\ x # first /\ x # second
          /\ (\A a : (a = first \/ a = second) => ((a = first) <=> Always(x # a))))
BY SMT DEF Always

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 0
Next == x' = second
\* The guard restricts a to first and second.
Check == ~(first # second /\ x # first /\ x # second
           /\ Always(x # first) /\ ~Always(x # second))

=================================================================

---- CONFIG issue310_quantified_always_expanded_stest ----
CONSTANTS first = 1 second = 2
INIT Init
NEXT Next
PROPERTY Check

=================================================================
\* fixed by git commit 1a93f7e50a931e597a525ba45451cd99da22b5a9 as part of https://github.com/tlaplus/tlapm/issues/355
