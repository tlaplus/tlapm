---- MODULE issue355_substitutivity_hidden_operator_stest ----

\* Let x be 1 initially and 0 afterwards. Then x = 1 holds, and
\* Ap(G, x) is [](x = x), which holds, while Ap(G, 1) is [](x = 1),
\* which fails.

EXTENDS Naturals, TLAPS

VARIABLE x

Ap(F(_), a) == F(a)
LEMMA ApDef == ASSUME NEW F(_), NEW a PROVE Ap(F, a) <=> F(a)
BY DEF Ap
LEMMA ApX == ASSUME NEW F(_) PROVE Ap(F, x) <=> F(x)
BY DEF Ap

G(y) == [](x = y)

THEOREM x = 1 /\ Ap(G, x) => Ap(G, 1)
BY ApDef, ApX

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = 1
Next == x' = 0
\* TLC cannot pass a temporal operator to Ap, so Check unfolds Ap.
Check == x = 1 /\ G(x) => G(1)

=============================================================================

---- CONFIG issue355_substitutivity_hidden_operator_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
Unfolding Ap and G by their definitions:

  Ap(G, x)
    = G(x)                           by the definition of Ap
    = [](x = x)                      by the definition of G

  Ap(G, 1)
    = G(1)                           by the definition of Ap
    = [](x = 1)                      by the definition of G

So the theorem is equivalent to

  x = 1 /\ [](x = x) => [](x = 1)

Counterexample: the behavior x = 1, x = 0, x = 0, ...

  x = 1                              holds in the first state
  [](x = x)                          holds, since x = x holds in every state
  [](x = 1)                          fails, since x = 1 fails in the second state

known: https://github.com/tlaplus/tlapm/issues/355
