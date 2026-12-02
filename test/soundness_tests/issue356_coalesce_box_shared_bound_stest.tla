---- MODULE issue356_coalesce_box_shared_bound_stest ----

\* Take S = {1, 2}, initially x = {1}, y = 1, then x = {2}, y = 2
\* forever. All assumptions hold,
\* but the conclusion initially requires 1 = 2.
\* The second bound shares the variable domain (Ditto).

EXTENDS Naturals, TLAPS

CONSTANT S
VARIABLES x, y

THEOREM ASSUME [](\A t, u \in x : t \in S),
               \A t \in S : [](y = t) => [](y = t + 1),
               [](\A t, u \in x : y = t)
        PROVE  [](\A t, u \in x : y = t + 1)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
