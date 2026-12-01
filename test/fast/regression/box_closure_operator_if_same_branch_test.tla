-------------- MODULE box_closure_operator_if_same_branch_test -------------

\* IF a THEN b ELSE b is b.

EXTENDS TLAPS

VARIABLES x, y

F(a, b) == IF a THEN b ELSE b

THEOREM ASSUME F([](x = 0), [](y = 0))
         PROVE [](F([](x = 0), [](y = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
