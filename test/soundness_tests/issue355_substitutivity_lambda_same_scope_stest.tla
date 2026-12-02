---- MODULE issue355_substitutivity_lambda_same_scope_stest ----

\* Let x be 1 initially and 0 afterwards. Then x = 1 holds, and
\* Ap(LAMBDA y : [](x = y), x) is [](x = x), which holds, while
\* Ap(LAMBDA y : [](x = y), 1) is [](x = 1), which fails.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap
LEMMA ApX == ASSUME NEW F(_) PROVE Ap(F, x) <=> F(x)
BY DEF Ap

THEOREM x = 1 /\ Ap(LAMBDA y : [](x = y), x) => Ap(LAMBDA y : [](x = y), 1)
BY ApDef, ApX

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 1
Next == x' = 0
\* TLC cannot pass a temporal operator to Ap, so Check unfolds Ap.
Lam(y) == [](x = y)
Check == x = 1 /\ Lam(x) => Lam(1)

=============================================================================

---- CONFIG issue355_substitutivity_lambda_same_scope_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Unfolding Ap by its definition and applying the LAMBDA:

  Ap(LAMBDA y : [](x = y), x)
    = (LAMBDA y : [](x = y))(x)      by the definition of Ap
    = [](x = x)                      substituting x for y

  Ap(LAMBDA y : [](x = y), 1)
    = (LAMBDA y : [](x = y))(1)      by the definition of Ap
    = [](x = 1)                      substituting 1 for y

So the theorem is equivalent to

  x = 1 /\ [](x = x) => [](x = 1)

Counterexample: the behavior x = 1, x = 0, x = 0, ...

  x = 1                              holds in the first state
  [](x = x)                          holds, since x = x holds in every state
  [](x = 1)                          fails, since x = 1 fails in the second state
