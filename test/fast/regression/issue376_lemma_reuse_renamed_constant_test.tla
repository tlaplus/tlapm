------------- MODULE issue376_lemma_reuse_renamed_constant_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a PROVE <>(v = a)
OMITTED

\* A different name for the constant.
LEMMA OtherName == ASSUME NEW c PROVE <>(v = c)
BY L

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/376
