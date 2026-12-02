---- MODULE issue356_coalesce_box_mixed_bound_stest ----

\* Take S = {1, 2}, initially x = {1}, y = 1, then x = {2}, y = 2
\* forever. All assumptions hold,
\* but the conclusion initially requires 1 = 2.
\* The constant-level domain comes first; a later domain is state-level.

EXTENDS Naturals, TLAPS

CONSTANT S
VARIABLES x, y

THEOREM ASSUME [](\A a \in S, t \in x : t \in S),
               \A t \in S : [](y = t) => [](y = t + 1),
               [](\A a \in S, t \in x : y = t)
        PROVE  [](\A a \in S, t \in x : y = t + 1)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
