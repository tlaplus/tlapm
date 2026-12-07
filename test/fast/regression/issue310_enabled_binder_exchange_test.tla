----------- MODULE issue310_enabled_binder_exchange_test -----------

EXTENDS TLAPS

VARIABLE x

\* The existential quantifiers commute. Swapping their order changes
\* the argument order of the abstracted ENABLED expression.
\* This valid implication accompanies the false mixed-quantifier variant.
THEOREM (\E a : \E b : ENABLED (x = a /\ x' = b))
     => (\E b : \E a : ENABLED (x = a /\ x' = b))
BY SMT

\* Workaround. Expand ENABLED before SMT so the next-state value of x
\* is represented by an explicit existential quantifier.
\* BY ExpandENABLED, SMT

===================================================================
stderr: status:proved
stderr: prover:smt
nostderr: status:failed
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/310
