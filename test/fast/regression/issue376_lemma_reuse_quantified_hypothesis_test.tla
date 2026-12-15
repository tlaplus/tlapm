------------- MODULE issue376_lemma_reuse_quantified_hypothesis_test --------------

\* https://github.com/tlaplus/tlapm/issues/376

EXTENDS TLAPS

VARIABLE v

\* A quantified hypothesis, instantiated with a differently named constant.
LEMMA QuantHyp == ASSUME NEW S, \A i \in S : <>(v = i), NEW c \in S
                  PROVE  <>(v = c)
BY SMT

=============================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/376
