---- MODULE issue310_quantified_declared_action_stest ----

\* Initially the argument of A is c for every a. When x changes to d,
\* the argument becomes a, so A can distinguish a = c from a = d.

EXTENDS TLAPS

CONSTANTS c, d
VARIABLE x

THEOREM ASSUME NEW ACTION A(_), c # d, x = c,
               \A a : (a = c) <=> A(IF x = c THEN c ELSE a)
        PROVE FALSE
BY SMT

=============================================================================
Take A(y) == (y' = c) and the step from x = c to x = d.
Let c = 1 and d = 2.

  A(IF x = c THEN c ELSE a)
    = ((IF x' = c THEN c ELSE a) = c)
    = ((IF d = c THEN c ELSE a) = c)
    = (a = c)                        since d # c

The quantified assumption holds for every a, so the assumptions are consistent.

known: Coalescing a declared ACTION operator drops the quantified argument a.
