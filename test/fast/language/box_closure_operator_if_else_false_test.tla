--------------- MODULE box_closure_operator_if_else_false_test --------------

\* IF a THEN a ELSE FALSE is a.  The then-branch is a => a.  FALSE is
\* constant, and ~[](x = 0) is diamond-closed.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN a ELSE FALSE

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
