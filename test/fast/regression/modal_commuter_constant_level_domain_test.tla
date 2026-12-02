---- MODULE modal_commuter_constant_level_domain_test ----

EXTENDS Naturals, TLAPS

CONSTANTS S, R
VARIABLE y

C == S \cup R
D(A) == A \cup R

\* A shared constant-level domain (including Ditto bounds) permits commuting.
THEOREM ASSUME [](\A t, u \in S : y = t + u)
        PROVE  \A t, u \in S : [](y = t + u)
OBVIOUS

THEOREM ASSUME \E t, u \in S : <>(y = t + u)
        PROVE  <>(\E t, u \in S : y = t + u)
OBVIOUS

\* Unbounded quantifiers still permit commuting.
THEOREM ASSUME [](\A t : y = t)
        PROVE  \A t : [](y = t)
OBVIOUS

THEOREM ASSUME \E t : <>(y = t)
        PROVE  <>(\E t : y = t)
OBVIOUS

\* Distinct constant-level domains.
THEOREM ASSUME [](\A t \in S, u \in R : y = t + u)
        PROVE  \A t \in S, u \in R : [](y = t + u)
OBVIOUS

THEOREM ASSUME \E t \in S, u \in R : <>(y = t + u)
        PROVE  <>(\E t \in S, u \in R : y = t + u)
OBVIOUS

\* Nested constant-level domains.
THEOREM ASSUME [](\A t \in S : \A u \in R : y = t + u)
        PROVE  \A t \in S : \A u \in R : [](y = t + u)
OBVIOUS

THEOREM ASSUME \E t \in S : \E u \in R : <>(y = t + u)
        PROVE  <>(\E t \in S : \E u \in R : y = t + u)
OBVIOUS

\* An operator-defined constant-level domain.
THEOREM ASSUME [](\A t \in C : y = t)
        PROVE  \A t \in C : [](y = t)
OBVIOUS

THEOREM ASSUME \E t \in C : <>(y = t)
        PROVE  <>(\E t \in C : y = t)
OBVIOUS

\* A constant-level actual argument substituted into a domain operator.
THEOREM ASSUME [](\A t \in D(S) : y = t)
        PROVE  \A t \in D(S) : [](y = t)
BY DEF D

THEOREM ASSUME \E t \in D(S) : <>(y = t)
        PROVE  <>(\E t \in D(S) : y = t)
BY DEF D

=============================================================================
