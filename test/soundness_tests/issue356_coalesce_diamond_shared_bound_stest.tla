---- MODULE issue356_coalesce_diamond_shared_bound_stest ----

\* Initially x = {1}, y = 2; then x = {2}, y = 1 forever.
\* Both assumptions hold,
\* but y never belongs to the quantified domain.
\* The second bound shares the variable domain (Ditto).

EXTENDS Naturals, TLAPS

VARIABLES x, y

THEOREM ASSUME <>(\E t, u \in x : t = 1),
               \A t \in {1} : <>(y = t)
        PROVE  <>(\E t, u \in x : y = t)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
