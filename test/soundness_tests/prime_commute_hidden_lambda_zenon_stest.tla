---- MODULE prime_commute_hidden_lambda_zenon_stest ----

\* D supplies the state variable x for a. The hidden operator H can
\* distinguish x from 1 even in a state where x = 1.

EXTENDS TLAPS

VARIABLE x

D(F(_)) == F(x)
LEMMA DefP == ASSUME NEW F(_) PROVE D(F)' <=> F(x')
BY DEF D

H(y) == ENABLED (y' = 1 /\ x' = 0)

THEOREM HiddenLambda == x' = 1 /\ D(LAMBDA a : H(1))' => D(LAMBDA a : H(a))'
BY DefP, Zenon

(*-------------------------- TLC counterexample ---------------------------*)

\* Take the step from x = 0 to x = 1.
Init == x = 0
Next == x' = 1
Check == [][HiddenLambda]_x

=============================================================================

---- CONFIG prime_commute_hidden_lambda_zenon_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Take the step from x = 0 to x = 1. Unfolding D and applying the LAMBDAs gives

  x' = 1 /\ H(1)' => H(x)'

In the second state, ENABLED ranges over successors of that state.

  H(1) = ENABLED (1 = 1 /\ x' = 0)  = TRUE
  H(x) = ENABLED (x' = 1 /\ x' = 0) = FALSE

So the theorem reduces to 1 = 1 /\ TRUE => FALSE.

known: https://github.com/tlaplus/tlapm/issues/355
