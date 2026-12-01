-------------- MODULE box_closure_operator_state_body_control_test --------------

\* y stays 0, and x is 1 initially and then 0.

EXTENDS TLAPS

VARIABLES x, y

Fstate(a) == a /\ (x = 1)

THEOREM ASSUME Fstate([](y = 0)) PROVE [](Fstate([](y = 0)))
BY PTL DEF Fstate

=============================================================================
stderr: status:failed
stderr: prover:ls4
stderr: reason:false
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
