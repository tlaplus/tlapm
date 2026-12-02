-------- MODULE issue310_operator_coalescing_setof_capture_stest --------

EXTENDS TLAPS

VARIABLE w

Always(A) == []A

\* The operator binding check must also reject this set-constructor variant.
\* Set constructors: start with w = {k}, then grow to {1, 2} with k = 1.
PSetOf(z, u) == {z : k \in w} = {u}
QSetOf(u)    == {k : k \in w} = {u}

THEOREM SetOfCapture ==
        ASSUME NEW k, w = {k}, Always(PSetOf(k, k))
        PROVE Always(QSetOf(k))
BY SMT DEF PSetOf, QSetOf

=================================================================
