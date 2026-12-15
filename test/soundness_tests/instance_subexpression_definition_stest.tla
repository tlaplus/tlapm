------------- MODULE instance_subexpression_definition_stest --------------

\* S!Def!1 is Helper = 1 with the definition Helper == 1 of M, so it holds.
\* It must not be read with the definition Helper == 0 of this module.

---- MODULE M ----
Helper == 1
Def == Helper = 1 /\ TRUE
====

Helper == 0

S == INSTANCE M

THEOREM ~ S!Def!1
BY DEF Helper

=============================================================================
