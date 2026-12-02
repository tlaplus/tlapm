---- MODULE issue356_coalesce_diamond_operator_bound_stest ----

\* Initially x = {1}, y = 2; then x = {2}, y = 1 forever.
\* For operator domains take R = {}. Both assumptions hold,
\* but y never belongs to the quantified domain.
\* The domain is a state-level operator left unexpanded by the proof.

EXTENDS Naturals, TLAPS

CONSTANT R
VARIABLES x, y

D == x \cup R

THEOREM ASSUME <>(\E t \in D : t = 1),
               \A t \in {1} : <>(y = t)
        PROVE  <>(\E t \in D : y = t)
OBVIOUS

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
