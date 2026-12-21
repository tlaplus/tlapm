---- MODULE submodule_enclosing_definition_test ----
(* A submodule can use the definitions of the modules that contain it,
   given before it. tlapm also processed each submodule as a module of
   its own, without these definitions, and failed with
   Operator "Act" not found. *)

Act(F) == F

---- MODULE Inner ----
P == Act(TRUE)

THEOREM InnerT == P
BY DEF P, Act

---- MODULE Low ----
Q == Act(P)

THEOREM LowT == Q
BY DEF Q, P, Act
====
====

====
stderr: All 2 obligations proved
nostderr: ending abnormally
nostderr: status:failed
