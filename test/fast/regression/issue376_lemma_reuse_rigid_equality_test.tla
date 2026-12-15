------------- MODULE issue376_lemma_reuse_rigid_equality_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE x

\* Equality of rigid values persists under modalities.
LEMMA RigidEq == ASSUME NEW a, NEW b, a = b, [](x = a) PROVE [](x = b)
BY SMT

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/376
