---- MODULE prime_commute_declared_op_arg_zenon_stest ----

\* DefP holds for a constant operator F. Passing a declared state operator
\* S to D gives S(x), whose prime can differ from S(1)' when x' = 1.

EXTENDS TLAPS

VARIABLE x

D(F(_)) == F(x)
LEMMA DefP == ASSUME NEW F(_) PROVE D(F)' <=> F(x')
BY DEF D

THEOREM ASSUME NEW STATE S(_), x' = 1, S(1)'
        PROVE D(S)'
BY DefP, Zenon

(*-------------------------- TLC counterexample ---------------------------*)

S(y) == ENABLED (y' = 1 /\ x' = 0)
Init == x = 0
Next == x' = 1
Check == [][x' = 1 /\ S(1)' => D(S)']_x

=============================================================================

---- CONFIG prime_commute_declared_op_arg_zenon_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Take S(y) == ENABLED (y' = 1 /\ x' = 0) and the step from x = 0 to x = 1.
Unfolding D gives

  x' = 1 /\ S(1)' => S(x)'

In the second state, ENABLED ranges over successors of that state.

  S(1) = ENABLED (1 = 1 /\ x' = 0)  = TRUE
  S(x) = ENABLED (x' = 1 /\ x' = 0) = FALSE

So the assumptions reduce to 1 = 1 /\ TRUE and the goal to FALSE.

known: https://github.com/tlaplus/tlapm/issues/355
