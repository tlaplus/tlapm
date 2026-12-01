------------- MODULE box_closure_operator_nested_stest --------------

EXTENDS TLAPS

VARIABLES x, y

\* Fnest calls Fneg, so both definitions are needed to expose the negation.
Fneg(a) == ~a
Fnest(a) == Fneg(a)

THEOREM ASSUME Fnest([](x = 0)) PROVE [](Fnest([](x = 0)))
BY PTL DEF Fnest, Fneg

============================================================
