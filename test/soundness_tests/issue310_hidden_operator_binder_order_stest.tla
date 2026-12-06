-------- MODULE issue310_hidden_operator_binder_order_stest --------

EXTENDS TLAPS

CONSTANTS first, second
VARIABLES x, y
Always(A) == []A

\* Take first = 1 and second = 2. Start x and y at 0, then let x
\* become 2 while y stays at 0. Only the antecedent's Always holds.
\* Both calls have the same current Boolean and the same pair of values
\* in binder order. The coalesced symbol must distinguish their roles.
THEOREM (first # second /\ x # first /\ x # second /\ y # first /\ y # second
         /\ (\E u, v : u = first /\ v = second /\ Always(x # u /\ y # v)))
     => (\E v, u : v = first /\ u = second /\ Always(x # u /\ y # v))
BY SMT

===================================================================
