---- MODULE box_closure_sequent_operator_negation_stest ----
EXTENDS TLAPS

VARIABLE x

Fneg(a) == ~a

\* Fneg(<>(x = 0)) is box-closed, not diamond-closed.
\* The sequent is equivalent to <>(x = 0), which is
\* not box-closed.
\* Counterexample: x is 0 initially, then 1 forever.

THEOREM
    ASSUME ASSUME Fneg(<>(x = 0)) PROVE FALSE
    PROVE [](Fneg(<>(x = 0)) => FALSE)
BY PTL

============================================================================
known: https://github.com/tlaplus/tlapm/pull/346
