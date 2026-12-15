---- MODULE issue376_rigid_equality_ptl_test ----

EXTENDS TLAPS

CONSTANTS a, b

THEOREM (a = b) => [](a = b)
BY PTL

================================================================
stderr: status:proved
stderr: prover:ls4
nostderr: status:failed
nostderr: ending abnormally
known: PTL omits the rigidity hypothesis for the coalesced equality (Coalescing, section 5).
