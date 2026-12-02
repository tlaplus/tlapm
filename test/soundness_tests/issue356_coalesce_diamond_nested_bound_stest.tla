---- MODULE issue356_coalesce_diamond_nested_bound_stest ----

\* Initially x = {1}, y = 2; then x = {2}, y = 1 forever.
\* Both assumptions hold,
\* but y never belongs to the quantified domain.
\* A constant-level outer domain must not hide a state-level inner domain.

EXTENDS Naturals, TLAPS

VARIABLES x, y

THEOREM ASSUME <>(\E a \in {1} : \E t \in x : t = 1),
               \A t \in {1} : <>(y = t)
        PROVE  <>(\E a \in {1} : \E t \in x : y = t)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
