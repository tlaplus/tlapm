-------- MODULE issue310_bound_var_capture_converse_lift_test --------

EXTENDS TLAPS

VARIABLE w
P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>

\* SMT uses c as the witness for Q(c). PTL lifts that implication with
\* P and Q hidden, so the temporal step sees two distinct propositions.
THEOREM ASSUME NEW c PROVE [](P(c, c)) => [](Q(c))
<1>1. P(c, c) => Q(c)
      BY SMT DEF P, Q
<1> QED BY <1>1, PTL

=================================================================
stderr: status:proved
stderr: status:proved
nostderr: status:failed
nostderr: Unexpected error
nostderr: Unexpected exception
nostd*: ending abnormally
