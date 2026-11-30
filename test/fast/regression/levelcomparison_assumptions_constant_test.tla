----------- MODULE levelcomparison_assumptions_constant_test -----------

\* P has level above c.  LevelComparison must reject the substitution.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME CONSTANT c PROVE c = c,
           STATE P
    PROVE P = P
BY LevelComparison

============================================================
stderr: obligations failed
