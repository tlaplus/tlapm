------------- MODULE let_instance_substitution_stest --------------

\* In the LET, Q!B(2) is 2 + k, since the instance substitutes k for c: the
\* theorem is false for every k other than 1.

EXTENDS Naturals

---- MODULE M ----
EXTENDS Naturals
CONSTANT c
B(u) == u + c
THEOREM T == B(0) = c
====

\* SANY does not find M if it is only instantiated in a LET
\* (https://github.com/tlaplus/tlaplus/issues/473)
I == INSTANCE M WITH c <- 0

THEOREM \A k \in Nat : LET Q == INSTANCE M WITH c <- k IN Q!B(2) = 3
OBVIOUS

=============================================================================
