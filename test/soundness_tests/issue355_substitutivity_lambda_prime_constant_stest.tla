---- MODULE issue355_substitutivity_lambda_prime_constant_stest ----

\* Ap(LAMBDA y : y' = 1, 1) is 1' = 1, that is 1 = 1, which holds,
\* while Ap(LAMBDA y : y' = 1, 2) is 2' = 1, that is 2 = 1, which
\* fails. So the equivalence is false in every behavior.

EXTENDS Naturals, TLAPS

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap

THEOREM PrimeConstant == Ap(LAMBDA y : y' = 1, 1) <=> Ap(LAMBDA y : y' = 1, 2)
BY ApDef

(*-------------------------- TLC counterexample ---------------------------*)

\* Use a non-stuttering step to check the action on constants.
VARIABLE x
Init == x = 0
Next == x' = 1
Check == [][PrimeConstant]_x

=============================================================================

---- CONFIG issue355_substitutivity_lambda_prime_constant_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
known: https://github.com/tlaplus/tlapm/issues/355
