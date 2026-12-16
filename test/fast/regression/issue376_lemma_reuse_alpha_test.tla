------------- MODULE issue376_lemma_reuse_alpha_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE v

\* [](\A i : F) is commuted to \A i : [](F), which leaves i free in the
\* coalesced formula. The two bound names must not matter.
LEMMA Alpha == ASSUME [](\A i : v # <<i>>) PROVE [](\A j : v # <<j>>)
BY SMT

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/376
