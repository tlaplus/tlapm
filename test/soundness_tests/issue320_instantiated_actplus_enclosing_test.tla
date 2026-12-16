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
result: 3
stderr: Operator "Act" not found
nostderr: status:proved
\* The TLAPM parser does not find Act, defined in the enclosing module,
\* where Inner uses it
sany-rejects: Cannot instantiate module Inner because it uses -+-> here.
