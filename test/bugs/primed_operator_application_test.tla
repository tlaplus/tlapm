---- MODULE primed_operator_application_test ----

(* Regression test for https://github.com/tlaplus/tlapm/issues/375

   The action frontend commutes the prime in F(c)' to an application whose
   operator is itself an expression.  Printing that expression while
   coalescing ENABLED used to abort the module before processing the later
   theorem.
*)

EXTENDS TLAPS

VARIABLE x

F(c) == x[c]
A(c) == x' = [x EXCEPT ![c] = 1]

THEOREM ASSUME NEW c, ENABLED <<A(c)>>_(F(c))
        PROVE ENABLED <<A(c)>>_(F(c))
  BY ENABLEDaxioms

THEOREM TRUE
  OBVIOUS

====
stderr: All 3 obligations proved
nostderr: Cannot print this
nostderr: ending abnormally
