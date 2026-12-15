------------- MODULE instance_subexpression_substitution_stest --------------

\* S!Def!1 is 2 = 1, since the instance substitutes 2 for c.  It must not be
\* read as c = 1 with the constant c of this module, which the theorem
\* assumes.

---- MODULE M ----
CONSTANT c
Def == c = 1 /\ c = c
====

CONSTANT c

S == INSTANCE M WITH c <- 2

THEOREM c = 1 => S!Def!1
OBVIOUS

=============================================================================
