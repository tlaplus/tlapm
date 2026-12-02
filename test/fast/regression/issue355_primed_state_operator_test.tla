---- MODULE issue355_primed_state_operator_test ----

\* Distance(o) == Sum(DistFun(o)) in the FiniteMonotonic CRDT proof.
\* Dist reads a variable, and Pass sends its argument to an operator
\* parameter, so that argument is not substitutive. Expanding Distance
\* under a prime leaves an application of the primed operator for
\* coalescing to print. The equality holds.

EXTENDS TLAPS

VARIABLE x

Dist(y) == x
Pass(F(_), a) == F(a)
Distance(y) == Pass(LAMBDA z : z, Dist(y))

THEOREM ASSUME NEW CONSTANT c PROVE Distance(c)' = Distance(c)'
BY DEF Distance

=============================================================================
