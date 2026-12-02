---- MODULE issue197_temporal_hypothesis_hidden_body_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197#issuecomment-5343485113
CONSTANT S
VARIABLE x

G(i) == [](x = i => <>(x # i))
H == \A i \in S : G(i)

THEOREM ASSUME NEW k \in S, H
        PROVE  G(k)
BY DEF H

================================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
