----------------- MODULE box_closure_operator_exists_test -----------------

\* b does not occur, so \E b : [](x = 0) is [](x = 0).

EXTENDS TLAPS

VARIABLE x

F(a) == \E b : a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
