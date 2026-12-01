-------------- MODULE box_closure_operator_diamond_body_control_test --------------

\* x is 1 initially and then 0 forever, so Fdiam holds only initially.

EXTENDS TLAPS

VARIABLE x

Fdiam(a) == <> (~a)

THEOREM ASSUME Fdiam([](x = 0)) PROVE [](Fdiam([](x = 0)))
BY PTL DEF Fdiam

=============================================================================
stderr: status:failed
stderr: prover:ls4
stderr: reason:false
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
