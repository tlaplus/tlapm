-------- MODULE issue310_quantified_always_hidden_stest --------

EXTENDS TLAPS

CONSTANTS first, second
VARIABLE x
Always(A) == []A

\* Take first = 1, second = 2, and x initially 0 and then 2 forever.
\* Keep Always hidden. Its single application is true for 1 and false
\* for 2 even though x # a is initially TRUE for both.
THEOREM ~(first # second /\ x # first /\ x # second
          /\ (\A a : (a = first \/ a = second) => ((a = first) <=> Always(x # a))))
BY SMT

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 0
Next == x' = second
\* The guard restricts a to first and second.
Check == ~(first # second /\ x # first /\ x # second
           /\ Always(x # first) /\ ~Always(x # second))

=================================================================

---- CONFIG issue310_quantified_always_hidden_stest ----
CONSTANTS first = 1 second = 2
INIT Init
NEXT Next
PROPERTY Check

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
