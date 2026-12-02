-------- MODULE issue310_quantified_always_inline_stest --------

EXTENDS TLAPS

CONSTANTS first, second
VARIABLE x

\* Take first = 1, second = 2, and x initially 0 and then 2 forever.
\* [](x # a) holds for 1 and fails for 2. Writing [] directly exercises
\* modal coalescing.
THEOREM ~(first # second /\ x # first /\ x # second
          /\ (\A a : (a = first \/ a = second) => ((a = first) <=> [](x # a))))
BY SMT

=================================================================
