------------- MODULE issue320_instantiated_actplus_oparg_test --------------

\* https://github.com/tlaplus/tlapm/issues/320

EXTENDS TLAPS

VARIABLE z

---- MODULE Inner ----
VARIABLES x, y
ApplyOp(Op(_, _), a, b) == Op(a, b)
P == ApplyOp(-+->, <>(x # y), FALSE)
====

I == INSTANCE Inner WITH x <- z, y <- z

THEOREM I!P <=> (<>(z # z) -+-> FALSE)
BY PTL DEF I!P, I!ApplyOp

==============================================================================
result: 0
stderr: Cannot instantiate module Inner because it uses -\+->
nostderr: status:proved
nostderr: ending abnormally
