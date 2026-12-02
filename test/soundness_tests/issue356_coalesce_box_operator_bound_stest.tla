---- MODULE issue356_coalesce_box_operator_bound_stest ----

\* Take S = {1, 2}, initially x = {1}, y = 1, then x = {2}, y = 2
\* forever. For operator domains take R = {}. All assumptions hold,
\* but the conclusion initially requires 1 = 2.
\* The domain is a state-level operator left unexpanded by the proof.

EXTENDS Naturals, TLAPS

CONSTANTS S, R
VARIABLES x, y

D == x \cup R

THEOREM ASSUME [](\A t \in D : t \in S),
               \A t \in S : [](y = t) => [](y = t + 1),
               [](\A t \in D : y = t)
        PROVE  [](\A t \in D : y = t + 1)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
