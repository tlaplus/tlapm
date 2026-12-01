------------ MODULE box_closure_operator_forall_implies_test ------------

\* \A b : (a => a) is TRUE.

EXTENDS TLAPS

VARIABLE x

F(a) == \A b : (a => a)

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
