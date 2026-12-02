-------- MODULE issue310_box_rigid_and_flexible_vars_stest --------

EXTENDS TLAPS

VARIABLES x, y

\* Both boxes depend on the same rigid parameter a. Let x and y start at
\* TRUE, let x stay TRUE, and let y become FALSE. Taking a = TRUE refutes
\* the implication even though the two variables agree initially.
THEOREM RigidParameter == \A a : (x = y /\ [](x = a)) => [](y = a)
BY SMT

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = TRUE /\ y = TRUE
Next == x' = TRUE /\ y' = FALSE
Check == RigidParameter!(TRUE)

=================================================================

---- CONFIG issue310_box_rigid_and_flexible_vars_stest ----
INIT Init
NEXT Next
PROPERTY Check

=================================================================
