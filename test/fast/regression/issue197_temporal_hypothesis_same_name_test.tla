---- MODULE issue197_temporal_hypothesis_same_name_test ----

EXTENDS TLAPS

\* https://github.com/tlaplus/tlapm/issues/197#issuecomment-5343485113
CONSTANT S
VARIABLE x

F == \A i \in S : [](x = i => <>(x # i))

THEOREM ASSUME NEW i \in S, F
        PROVE  [](x = i => <>(x # i))
BY DEF F

================================================================
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
