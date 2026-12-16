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

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
