---- MODULE prime_commute_declared_lambda_zenon_stest ----

\* D supplies the state variable x for a. A declared state operator S
\* need not be Leibniz in the argument a of S(a).

EXTENDS TLAPS

VARIABLE x

D(F(_)) == F(x)
LEMMA DefP == ASSUME NEW F(_) PROVE D(F)' <=> F(x')
BY DEF D

THEOREM ASSUME NEW STATE S(_), x' = 1, D(LAMBDA a : S(1))'
        PROVE D(LAMBDA a : S(a))'
BY DefP, Zenon

(*-------------------------- TLC counterexample ---------------------------*)

S(y) == ENABLED (y' = 1 /\ x' = 0)
Init == x = 0
Next == x' = 1
Check == [][x' = 1 /\ D(LAMBDA a : S(1))' => D(LAMBDA a : S(a))']_x

=============================================================================

---- CONFIG prime_commute_declared_lambda_zenon_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Take S(y) == ENABLED (y' = 1 /\ x' = 0) and the step from x = 0 to x = 1.
Unfolding D and applying the LAMBDAs gives

  x' = 1 /\ S(1)' => S(x)'

In the second state, ENABLED ranges over successors of that state.

  S(1) = ENABLED (1 = 1 /\ x' = 0)  = TRUE
  S(x) = ENABLED (x' = 1 /\ x' = 0) = FALSE

So the assumptions reduce to 1 = 1 /\ TRUE and the goal to FALSE.

known: https://github.com/tlaplus/tlapm/issues/355
