----- MODULE levelcomparison_assumptions_greedy_success_test -----

EXTENDS TLAPS

THEOREM GreedySuccess ==
    ASSUME ASSUME NEW c, NEW e, c = 0, c = e
           PROVE e = 0,
           NEW d, NEW g, NEW f,
           g = 0,
           d = 0,
           g = f
    PROVE f = 0
BY LevelComparison

============================================================
known: https://github.com/tlaplus/tlapm/issues/338
