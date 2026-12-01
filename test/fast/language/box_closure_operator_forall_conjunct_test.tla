------------ MODULE box_closure_operator_forall_conjunct_test ------------

\* b does not occur, and [](x = 0) /\ [](x = 0) is [](x = 0).  The
\* quantifier is closed when that body is.

EXTENDS TLAPS

VARIABLE x

F(a) == \A b : (a /\ a)

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
