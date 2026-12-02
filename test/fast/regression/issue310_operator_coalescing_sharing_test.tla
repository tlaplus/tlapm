-------- MODULE issue310_operator_coalescing_sharing_test --------
EXTENDS TLAPS

VARIABLES x, y, z

Left(A, B) == []A /\ B
Right(A, B) == A /\ []B
Both(A, B) == []A /\ []B

\* Substitutive arguments may differ syntactically while the retained
\* non-substitutive argument stays the same. Keep the operators hidden.
THEOREM ASSUME y = z, Left(x, y) PROVE Left(x, z)
BY SMT

THEOREM ASSUME y = z, Right(y, x) PROVE Right(z, x)
BY SMT

\* Rigid arguments may also share an abstract operator: equality of rigid
\* values persists under modalities, even in a non-substitutive position.
THEOREM ASSUME NEW a, NEW b, a = b, Both(x, a) PROVE Both(x, b)
BY SMT

=================================================================
stderr: status:proved
stderr: prover:smt
nostderr: status:failed
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
