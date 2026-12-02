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

=================================================================
\* fixed by git commit 1a93f7e50a931e597a525ba45451cd99da22b5a9 as part of https://github.com/tlaplus/tlapm/issues/355
