---- MODULE issue320_instantiated_actplus_unused_test ----

\* https://github.com/tlaplus/tlapm/issues/320
\* -+-> occurs only in Unused, which this instantiation does not include.

---- MODULE Outer ----

    ---- MODULE Unused ----
    P == TRUE -+-> FALSE
    ====

    Q == TRUE
====

I == INSTANCE Outer

THEOREM I!Q
OBVIOUS

=============================================================================
result: 0
stderr: status:failed
nostderr: status:proved
nostderr: Cannot instantiate module
nostderr: ending abnormally
