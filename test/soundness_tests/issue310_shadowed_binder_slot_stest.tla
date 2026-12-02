------------- MODULE issue310_shadowed_binder_slot_stest --------------

\* Take k = 2 and w = <<1, 1, 2>> forever. Then P(2) holds with the
\* bound k = 1, and R(2) fails because the second component of w is 1,
\* not 2.

EXTENDS TLAPS

VARIABLE w

P(z) == \E k : [](w = <<k, k, z>>)
R(z) == \E k : [](w = <<k, z, z>>)

THEOREM ASSUME NEW k PROVE P(k) => R(k)
BY SMT DEF P, R

========================================================================
known: https://github.com/tlaplus/tlapm/issues/310
