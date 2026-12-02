---- MODULE issue356_coalesce_diamond_state_bound_stest ----

\* Initially x = {1}, y = 2; then x = {2}, y = 1 forever.
\* Both assumptions hold: x initially contains 1, and y eventually equals 1.
\* The conclusion fails because y never belongs to x.

EXTENDS Naturals, TLAPS

VARIABLES x, y

THEOREM ASSUME <>(\E t \in x : t = 1),
               \A t \in {1} : <>(y = t)
        PROVE  <>(\E t \in x : y = t)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
