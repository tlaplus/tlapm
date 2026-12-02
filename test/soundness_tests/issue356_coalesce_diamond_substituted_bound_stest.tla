---- MODULE issue356_coalesce_diamond_substituted_bound_stest ----

\* Initially x = {1}, y = 2; then x = {2}, y = 1 forever.
\* For operator domains take R = {}. Both assumptions hold,
\* but y never belongs to the quantified domain.
\* DEF substitutes x into D before normalization and modal commuting.

EXTENDS Naturals, TLAPS

CONSTANT R
VARIABLES x, y

D(A) == A \cup R

THEOREM ASSUME <>(\E t \in D(x) : t = 1),
               \A t \in {1} : <>(y = t)
        PROVE  <>(\E t \in D(x) : y = t)
BY DEF D

=============================================================================

known: https://github.com/tlaplus/tlapm/issues/356
