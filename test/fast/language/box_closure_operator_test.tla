------------------- MODULE box_closure_operator_test -------------------

\* Operators whose bodies really are box-closed when the arguments are.
\* Expand each definition so PTL can reason about its body.

EXTENDS TLAPS

VARIABLES x, y

\* [](x = 0) is already boxed.
Fid(a) == a

THEOREM ASSUME Fid([](x = 0)) PROVE [](Fid([](x = 0)))
BY PTL DEF Fid

\* A conjunction of a formula with itself.
Fboth(a) == a /\ a

THEOREM ASSUME Fboth([](x = 0)) PROVE [](Fboth([](x = 0)))
BY PTL DEF Fboth

\* Double negation does not change [](x = 0).
Fnn(a) == ~~a

THEOREM ASSUME Fnn([](x = 0)) PROVE [](Fnn([](x = 0)))
BY PTL DEF Fnn

\* Both arguments are boxed, and so is their conjunction.
Fand(a, b) == a /\ b

THEOREM ASSUME Fand([](x = 0), [](y = 0))
         PROVE [](Fand([](x = 0), [](y = 0)))
BY PTL DEF Fand

\* Both arguments are boxed, and so is their disjunction.
For(a, b) == a \/ b

THEOREM ASSUME For([](x = 0), [](y = 0))
         PROVE [](For([](x = 0), [](y = 0)))
BY PTL DEF For

\* The second definition is the identity, so this is [](x = 0) again.
Fnest(a) == Fid(a)

THEOREM ASSUME Fnest([](x = 0)) PROVE [](Fnest([](x = 0)))
BY PTL DEF Fnest, Fid

\* Builtin combinations the same closure rules accept.  Each operand of
\* /\ and \/ is a box, and ~<> (x = 0) is [](x # 0).
THEOREM ([](x = 0) /\ [](y = 0)) => []([](x = 0) /\ [](y = 0))
BY PTL

THEOREM ([](x = 0) \/ [](y = 0)) => []([](x = 0) \/ [](y = 0))
BY PTL

THEOREM (~<>(x = 0)) => [](~<>(x = 0))
BY PTL

=============================================================================
