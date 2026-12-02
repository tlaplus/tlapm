---- MODULE issue320_instantiated_actplus_enclosing_outer_test ----

\* zInner sorts after this module, so the outer module is elaborated first
\* and Act is in scope. Instantiation must be rejected before the false
\* theorem is proved. https://github.com/tlaplus/tlapm/issues/320

EXTENDS TLAPS

VARIABLE z

Act(F, G) == F -+-> G

---- MODULE zInner ----
VARIABLES x, y
P == Act(<>(x # y), FALSE)
====

I == INSTANCE zInner WITH x <- z, y <- z

THEOREM I!P <=> (<>(z # z) -+-> FALSE)
BY PTL DEF I!P, Act

=============================================================================
result: 0
stderr: Cannot instantiate module zInner because it uses -\+->
nostderr: status:proved
nostderr: ending abnormally
