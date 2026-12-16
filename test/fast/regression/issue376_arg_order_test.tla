------------- MODULE issue376_arg_order_test --------------

\* https://github.com/tlaplus/tlapm/issues/376
\* The lemma and the goal declare a and b in opposite orders. The
\* coalesced symbol for <>(v = <<a, b>>) must be the same function of
\* its arguments in both, so that L instantiates to the goal.

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a, NEW b, a = 1, b = 2
           PROVE  <>(v = <<a, b>>)
OMITTED

LEMMA Good == ASSUME NEW b, NEW a, a = 1, b = 2
              PROVE  <>(v = <<a, b>>)
BY L

===========================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/376
