---- MODULE issue356_coalesce_box_state_bound_stest ----

\* Take S = {1, 2}, with x = {1}, y = 1 initially and then
\* x = {2}, y = 2 forever. Every member of x belongs to S and equals y.
\* For each fixed t in S, [](y = t) is false, so the implication holds
\* vacuously. The conclusion fails initially because it requires 1 = 2.

EXTENDS Naturals, TLAPS

CONSTANT S
VARIABLES x, y

THEOREM ASSUME [](\A t \in x : t \in S),
                                \A t \in S : [](y = t) => [](y = t + 1),
                                [](\A t \in x : y = t)
                         PROVE  [](\A t \in x : y = t + 1)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
