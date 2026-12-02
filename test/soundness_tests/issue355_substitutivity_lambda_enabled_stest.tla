---- MODULE issue355_substitutivity_lambda_enabled_stest ----

\* Take a step from x = 0 to x = 1. Then x' = 1 holds, and
\* Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), 1) is ENABLED (x' = 0),
\* which holds, while Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), x') is
\* ENABLED (x' = 0 /\ x' = 1), which fails.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap
LEMMA ApXp == ASSUME NEW F(_) PROVE Ap(F, x') <=> F(x')
BY DEF Ap

THEOREM LambdaEnabled == x' = 1 /\ Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), 1)
          => Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), x')
BY ApDef, ApXp

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 0
Next == x' = 1
Check == [][LambdaEnabled]_x

=============================================================================

---- CONFIG issue355_substitutivity_lambda_enabled_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Unfolding Ap by its definition and applying the LAMBDA:

  Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), 1)
    = (LAMBDA y : ENABLED (x' = 0 /\ y = 1))(1)
                                     by the definition of Ap
    = ENABLED (x' = 0 /\ 1 = 1)      substituting 1 for y
    = ENABLED (x' = 0)

  Ap(LAMBDA y : ENABLED (x' = 0 /\ y = 1), x')
    = (LAMBDA y : ENABLED (x' = 0 /\ y = 1))(x')
                                     by the definition of Ap
    = ENABLED (x' = 0 /\ x' = 1)     substituting x' for y
    = ENABLED FALSE
    = FALSE

So the theorem is equivalent to

  x' = 1 /\ ENABLED (x' = 0) => FALSE

Counterexample: the step from x = 0 to x = 1.

  x' = 1                             holds, since x = 1 in the second state
  ENABLED (x' = 0)                   holds, since some successor of the first
                                     state has x = 0

