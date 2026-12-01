--------------- MODULE box_closure_operator_if_true_neg_test ---------------

\* IF a THEN ~~TRUE ELSE a is a.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN ~~TRUE ELSE a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
