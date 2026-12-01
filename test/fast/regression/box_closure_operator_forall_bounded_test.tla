------------ MODULE box_closure_operator_forall_bounded_test ------------

\* b does not occur and {0} is non-empty, so \A b \in {0} : [](x = 0)
\* is [](x = 0).

EXTENDS TLAPS

VARIABLE x

F(a) == \A b \in {0} : a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
