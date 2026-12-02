---------- MODULE issue310_bound_var_capture_converse_test ----------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>

\* Whenever P(k, k) holds, the outer k is a witness for Q(k).
\* The two modal terms share a printed form despite their different bindings.
\* This valid converse accompanies the false binding-capture theorem.
\* SMT sees two opaque boxed predicates and cannot use the witness.
THEOREM ASSUME NEW k PROVE [](P(k, k)) => [](Q(k))
BY SMT DEF P, Q

\* Workaround. Prove the state-level implication with SMT and lift it
\* through [] with PTL by replacing the BY line with these steps.
\* <1>1. P(k, k) => Q(k)
\*     BY SMT DEF P, Q
\* <1> QED
\*     BY <1>1, PTL

====================================================================
stderr: status:failed
stderr: prover:smt
stderr: SMT failed with status = sat
nostderr: status:proved
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/310
