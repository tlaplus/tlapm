------------- MODULE levelcomparison_assumptions_level_test -------------

\* Q has level below P, and Q => Q is P => P after that substitution.
\* The theorem is valid.

EXTENDS TLAPS

THEOREM
    ASSUME ASSUME TEMPORAL P, P => P PROVE P => P,
           STATE Q,
           Q => Q
    PROVE Q => Q
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
