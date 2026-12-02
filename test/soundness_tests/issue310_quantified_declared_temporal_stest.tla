---- MODULE issue310_quantified_declared_temporal_stest ----

\* Initially the argument of T is c for every a. When x changes to d,
\* the argument becomes a, so T can distinguish a = c from a = d.

EXTENDS TLAPS

CONSTANTS c, d
VARIABLE x

THEOREM ASSUME NEW TEMPORAL T(_), c # d, x = c,
               \A a : (a = c) <=> T(IF x = c THEN c ELSE a)
        PROVE FALSE
BY SMT

=============================================================================
Take T(y) == [](y = c) and the behavior x = c, d, d, ...
Let c = 1 and d = 2.

  T(IF x = c THEN c ELSE a)
    = []((IF x = c THEN c ELSE a) = c)
    = (c = c) /\ (a = c)             since x = d after the first state
    = (a = c)

The quantified assumption holds for every a, so the assumptions are consistent.

known: Coalescing a declared TEMPORAL operator drops the quantified argument a.
