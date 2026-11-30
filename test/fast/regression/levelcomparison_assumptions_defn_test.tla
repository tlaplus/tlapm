------------- MODULE levelcomparison_assumptions_defn_test -------------
EXTENDS TLAPS

Foo(a) == a
Bar(a) == a

THEOREM
    ASSUME ASSUME NEW c PROVE Foo(c) = c,
           NEW d
    PROVE Bar(d) = d
BY LevelComparison

============================================================
stderr: obligations failed
