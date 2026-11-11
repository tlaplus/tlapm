-------------- MODULE box_closure_operator_if_double_neg_test --------------

\* IF a THEN ~~a ELSE TRUE is TRUE.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN ~~a ELSE TRUE

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL

=============================================================================
