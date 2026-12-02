----------- MODULE issue310_enabled_binder_exchange_ptl_test -----------

EXTENDS TLAPS

VARIABLE x

\* The existential quantifiers commute. PTL treats each quantified
\* expression as an atom, so it cannot establish this equivalence.
THEOREM (\E a : \E b : ENABLED (x = a /\ x' = b))
     => (\E b : \E a : ENABLED (x = a /\ x' = b))
BY PTL

===================================================================
stderr: status:failed
stderr: prover:ls4
stderr: reason:false
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
