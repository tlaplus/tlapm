------------- MODULE multiarg_fcn_outer_shift_stest --------------

\* The theorem is false for k = 1: the function maps <<1, 4>> to k.

EXTENDS TLAPS

THEOREM ASSUME NEW k PROVE [x \in {1}, c \in {4} |-> k][1, 4] = <<1, 4>>
BY SMT

=============================================================
