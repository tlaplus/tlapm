----- MODULE levelcomparison_assumptions_greedy_failure_test -----

EXTENDS TLAPS

THEOREM GreedyFailure ==
    ASSUME ASSUME NEW c, NEW e, c = 0, c = e
           PROVE e = 0,
           NEW d, NEW g, NEW f,
           d = 0,
           g = 0,
           g = f
    PROVE f = 0
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
