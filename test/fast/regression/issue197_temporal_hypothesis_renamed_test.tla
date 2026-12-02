---- MODULE issue197_temporal_hypothesis_renamed_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197#issuecomment-5343485113
CONSTANT S
VARIABLE x

F == \A i \in S : [](x = i => <>(x # i))

THEOREM ASSUME NEW k \in S, F
        PROVE  [](x = k => <>(x # k))
BY DEF F

================================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
stretch: 1
known: https://github.com/tlaplus/tlapm/issues/197#issuecomment-5343485113
