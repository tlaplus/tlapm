------------- MODULE issue376_lemma_reuse_same_name_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a PROVE <>(v = a)
OMITTED

\* The same statement as L.
LEMMA SameName == ASSUME NEW a PROVE <>(v = a)
BY L

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
