---- MODULE issue355_substitutivity_lambda_prime_stest ----

\* Take a step from x = 1 to x = 0. Then x = 1 holds, and
\* Ap(LAMBDA y : y' = 1, 1) is 1 = 1, which holds, while
\* Ap(LAMBDA y : y' = 1, x) is x' = 1, which fails.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap
LEMMA ApX == ASSUME NEW F(_) PROVE Ap(F, x) <=> F(x)
BY DEF Ap

THEOREM LambdaPrime == x = 1 /\ Ap(LAMBDA y : y' = 1, 1) => Ap(LAMBDA y : y' = 1, x)
BY ApDef, ApX

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 1
Next == x' = 0
Check == [][LambdaPrime]_x

=============================================================================

---- CONFIG issue355_substitutivity_lambda_prime_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Unfolding Ap by its definition and applying the LAMBDA:

  Ap(LAMBDA y : y' = 1, 1)
    = (LAMBDA y : y' = 1)(1)         by the definition of Ap
    = 1' = 1                         substituting 1 for y
    = 1 = 1                          since the prime of a constant is itself
    = TRUE

  Ap(LAMBDA y : y' = 1, x)
    = (LAMBDA y : y' = 1)(x)         by the definition of Ap
    = x' = 1                         substituting x for y

So the theorem is equivalent to

  x = 1 => x' = 1

Counterexample: the step from x = 1 to x = 0.

  x = 1                              holds in the first state
  x' = 1                             fails, since x = 0 in the second state
