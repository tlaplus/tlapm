---------------- MODULE box_closure_operator_if_then_true_test ----------------

\* IF a THEN TRUE ELSE a is a.  a => TRUE is TRUE, and ~[](x = 0) is
\* diamond-closed, so ~a => a is box-closed when a is a box.

EXTENDS TLAPS

VARIABLE x

F(a) == IF a THEN TRUE ELSE a

THEOREM ASSUME F([](x = 0)) PROVE [](F([](x = 0)))
BY PTL DEF F

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/338
