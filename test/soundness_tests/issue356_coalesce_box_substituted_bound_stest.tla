---- MODULE issue356_coalesce_box_substituted_bound_stest ----

\* Take S = {1, 2}, initially x = {1}, y = 1, then x = {2}, y = 2
\* forever. For operator domains take R = {}. All assumptions hold,
\* but the conclusion initially requires 1 = 2.
\* DEF substitutes x into D before normalization and modal commuting.

EXTENDS Naturals, TLAPS

CONSTANTS S, R
VARIABLES x, y

D(A) == A \cup R

THEOREM ASSUME [](\A t \in D(x) : t \in S),
               \A t \in S : [](y = t) => [](y = t + 1),
               [](\A t \in D(x) : y = t)
        PROVE  [](\A t \in D(x) : y = t + 1)
BY DEF D

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
