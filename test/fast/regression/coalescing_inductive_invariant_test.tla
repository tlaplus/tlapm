---- MODULE coalescing_inductive_invariant_test ----

EXTENDS TLAPS

VARIABLES x, y

vars == <<x, y>>
Init == x = 0 /\ y = 1
Swap == x' = y /\ y' = x
Inv == x # y

THEOREM Init /\ [][Swap]_vars => []Inv
<1>1. Init => Inv
      BY SMT DEF Init, Inv
<1>2. Inv /\ [Swap]_vars => Inv'
      BY SMT DEF Inv, Swap, vars
<1> QED BY <1>1, <1>2, PTL

================================================================
stderr: All [0-9]+ obligations proved
nostderr: status:failed
nostderr: ending abnormally
