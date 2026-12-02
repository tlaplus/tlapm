---- MODULE issue310_quantified_declared_state_stest ----

\* Initially the argument of S is c for every a. When x changes to d,
\* the argument becomes a, so S can distinguish a = c from a = d.

EXTENDS TLAPS

CONSTANTS c, d
VARIABLE x

THEOREM ASSUME NEW STATE S(_), c # d, x = c,
               \A a : (a = c) <=> S(IF x = c THEN c ELSE a)
        PROVE FALSE
BY SMT

=============================================================================
Take S(y) == ENABLED (x' = d /\ y' = c) and x = c.
Let c = 1 and d = 2.

  S(IF x = c THEN c ELSE a)
    = ENABLED (x' = d /\ (IF x' = c THEN c ELSE a) = c)
    = ENABLED (x' = d /\ a = c)      since d # c
    = (a = c)                        by choosing x' = d

The quantified assumption holds for every a, so the assumptions are consistent.

known: Coalescing a declared STATE operator drops the quantified argument a.
