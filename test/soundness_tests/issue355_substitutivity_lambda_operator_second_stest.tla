---- MODULE issue355_substitutivity_lambda_operator_second_stest ----

\* Let x be 1 initially and 0 afterwards. Then x = 1 holds, and
\* ApR(x, LAMBDA y : [](x = y)) is [](x = x), which holds, while
\* ApR(1, LAMBDA y : [](x = y)) is [](x = 1), which fails.

EXTENDS Naturals, TLAPS

VARIABLE x

ApR(a, F(_)) == F(a)
LEMMA ApRDef == ASSUME NEW F(_), NEW a PROVE ApR(a, F) <=> F(a)
BY DEF ApR
LEMMA ApRX == ASSUME NEW F(_) PROVE ApR(x, F) <=> F(x)
BY DEF ApR

THEOREM x = 1 /\ ApR(x, LAMBDA y : [](x = y)) => ApR(1, LAMBDA y : [](x = y))
BY ApRDef, ApRX

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 1
Next == x' = 0
\* TLC cannot pass a temporal operator to ApR, so Check unfolds ApR.
Lam(y) == [](x = y)
Check == x = 1 /\ Lam(x) => Lam(1)

=============================================================================

---- CONFIG issue355_substitutivity_lambda_operator_second_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Unfolding ApR by its definition and applying the LAMBDA:

  ApR(x, LAMBDA y : [](x = y))
    = (LAMBDA y : [](x = y))(x)      by the definition of ApR
    = [](x = x)                      substituting x for y

  ApR(1, LAMBDA y : [](x = y))
    = (LAMBDA y : [](x = y))(1)      by the definition of ApR
    = [](x = 1)                      substituting 1 for y

So the theorem is equivalent to

  x = 1 /\ [](x = x) => [](x = 1)

Counterexample: the behavior x = 1, x = 0, x = 0, ...

  x = 1                              holds in the first state
  [](x = x)                          holds, since x = x holds in every state
  [](x = 1)                          fails, since x = 1 fails in the second state

