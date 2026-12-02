---- MODULE issue310_binder_shadows_constant_test ----

CONSTANT k

\* SANY reports a multiply-defined symbol for this binder.
THEOREM \A k : k = k
OBVIOUS

================================================================
command: ${TLAPM} --parser tlapm -N --nofp ${FILE}
result: 3
nostderr: ending abnormally
known: https://github.com/tlaplus/tlapm/issues/310
