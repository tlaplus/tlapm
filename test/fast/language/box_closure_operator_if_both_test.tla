------------------ MODULE box_closure_operator_if_both_test -----------------

\* IF a THEN a ELSE a is a.  The then-branch is a => a.  The else-branch
\* is ~a => a, which is box-closed when a is a box.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN a ELSE a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
