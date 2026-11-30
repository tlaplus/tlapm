----------- MODULE levelcomparison_assumptions_increase_test -----------
EXTENDS TLAPS

THEOREM
    ASSUME ASSUME STATE P PROVE P => P,
           ACTION A
    PROVE A => A
BY LevelComparison

============================================================
stderr: obligations failed
