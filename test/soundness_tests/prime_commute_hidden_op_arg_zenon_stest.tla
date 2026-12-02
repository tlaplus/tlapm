---- MODULE prime_commute_hidden_op_arg_zenon_stest ----

\* DefP holds for a constant operator F. Passing the hidden operator H
\* to D gives H(x), whose prime can differ from H(1)' when x' = 1.

EXTENDS TLAPS

VARIABLE x

D(F(_)) == F(x)
LEMMA DefP == ASSUME NEW F(_) PROVE D(F)' <=> F(x')
BY DEF D

H(y) == ENABLED (y' = 1 /\ x' = 0)

THEOREM HiddenOperator == x' = 1 /\ H(1)' => D(H)'
BY DefP, Zenon

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 0
Next == x' = 1
Check == [][HiddenOperator]_x

=============================================================================

---- CONFIG prime_commute_hidden_op_arg_zenon_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Take the step from x = 0 to x = 1. Unfolding D gives

  x' = 1 /\ H(1)' => H(x)'

In the second state, ENABLED ranges over successors of that state.

  H(1) = ENABLED (1 = 1 /\ x' = 0)  = TRUE
  H(x) = ENABLED (x' = 1 /\ x' = 0) = FALSE

So the theorem reduces to 1 = 1 /\ TRUE => FALSE.

known: https://github.com/tlaplus/tlapm/issues/355
