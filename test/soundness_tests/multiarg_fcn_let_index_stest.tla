------------- MODULE multiarg_fcn_let_index_stest --------------

\* The theorem is false: the function maps <<<<7, 8>>, 4>> to 4, and 4 # 8.

EXTENDS TLAPS

THEOREM [x \in {<<7, 8>>}, c \in {4} |-> c][<<7, 8>>, 4] = 8
BY SMT

=============================================================
