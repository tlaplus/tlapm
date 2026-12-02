-------- MODULE issue310_operator_coalescing_prime_capture_stest --------

EXTENDS TLAPS

VARIABLE w

P(z, u) == \E k : w = <<z, u>>
Q(u)    == \E k : w = <<k, u>>

\* Prime uses the same non-substitutive operator path. The next state
\* w' = <<1, 2>> with k = 2 makes Next(Q(k)) true and Next(P(k, k)) false.
Next(A) == A'

THEOREM PrimeCapture ==
        ASSUME NEW k, w = <<k, k>>, Next(Q(k))
        PROVE Next(P(k, k))
BY SMT DEF P, Q

=================================================================
known: https://github.com/tlaplus/tlapm/issues/310
