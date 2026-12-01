---------------- MODULE box_closure_operator_if_else_true_test ----------------

\* IF a THEN a ELSE TRUE is TRUE.  a => a and ~a => TRUE are both TRUE.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN a ELSE TRUE

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
