------------- MODULE issue376_lemma_reuse_extra_decl_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a PROVE <>(v = a)
OMITTED

\* An extra declaration moves a to another position.
LEMMA ExtraDecl == ASSUME NEW d, NEW a PROVE <>(v = a)
BY L

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
