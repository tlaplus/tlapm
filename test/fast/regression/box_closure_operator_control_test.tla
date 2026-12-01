-------------- MODULE box_closure_operator_control_test --------------

\* Negating a state formula need not make it box-closed. x is 1 and
\* then 0 forever.

EXTENDS TLAPS

VARIABLE x

Fneg(a) == ~a

THEOREM ASSUME Fneg(x = 0) PROVE [](Fneg(x = 0))
BY PTL DEF Fneg

=============================================================================
stderr: status:failed
stderr: prover:ls4
stderr: reason:false
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
