---- MODULE issue355_primed_state_operator_test ----

\* Distance(o) == Sum(DistFun(o)) in the FiniteMonotonic CRDT proof.
\* Dist reads a variable, and Pass sends its argument to an operator
\* parameter, so that argument is not substitutive. Expanding Pass too
\* reduces the goal to Dist(c)' = Dist(c)'.

EXTENDS TLAPS

VARIABLE x

Dist(y) == x
Pass(F(_), a) == F(a)
Distance(y) == Pass(LAMBDA z : z, Dist(y))

THEOREM ASSUME NEW CONSTANT c PROVE Distance(c)' = Distance(c)'
BY DEF Distance, Pass

=============================================================================
