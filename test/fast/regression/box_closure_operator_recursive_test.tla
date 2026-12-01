------------- MODULE box_closure_operator_recursive_test -------------

\* A recursive operator definition.  Its parameter is at most an action,
\* so the argument is the state formula x = 0.  TLAPS rejects the
\* definition before box_closure classifies the application.

EXTENDS TLAPS

VARIABLE x

RECURSIVE F(_)
F(a) == a \/ F(a)

THEOREM ASSUME F(x = 0) PROVE [](F(x = 0))
BY PTL DEF F

=============================================================================
result: 3
stderr: Recursive operators not supported by TLAPS
nostderr: status:proved
