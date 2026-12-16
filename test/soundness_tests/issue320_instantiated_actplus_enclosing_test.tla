---------- MODULE issue320_instantiated_actplus_enclosing_test ----------

EXTENDS TLAPS

VARIABLE z

Act(F, G) == F -+-> G

---- MODULE Inner ----
VARIABLES x, y
P == Act(<>(x # y), FALSE)
====

I == INSTANCE Inner WITH x <- z, y <- z

THEOREM I!P <=> (<>(z # z) -+-> FALSE)
BY PTL DEF I!P, Act

=============================================================================
result: 0
stderr: Cannot instantiate module Inner because it uses -\+->
nostderr: status:proved
nostderr: ending abnormally
