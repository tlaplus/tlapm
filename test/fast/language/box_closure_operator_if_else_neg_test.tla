---------------- MODULE box_closure_operator_if_else_neg_test ----------------

\* IF a THEN a ELSE ~a is TRUE.  a => a and ~a => ~a are both TRUE.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN a ELSE ~a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
