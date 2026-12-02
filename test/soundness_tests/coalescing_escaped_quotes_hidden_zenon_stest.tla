---- MODULE coalescing_escaped_quotes_hidden_zenon_stest ----
EXTENDS TLAPS

VARIABLE x

D(F(_)) == F(1)

THEOREM HiddenImplication == D(LAMBDA y : x = <<"a", "b">>)
     => D(LAMBDA y : x = <<"a\", \"b">>)
BY Zenon

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = <<"a", "b">>
Next == UNCHANGED x
Check == HiddenImplication

=============================================================================

---- CONFIG coalescing_escaped_quotes_hidden_zenon_stest ----
INIT Init
NEXT Next
INVARIANT Check

=============================================================================
flags: --parser sany

Let x = <<"a", "b">>.  Unfolding D and applying the two LAMBDAs gives

  <<"a", "b">> = <<"a", "b">> => <<"a", "b">> = <<"a\", \"b">>

The antecedent holds.  The consequent equates a two-element tuple with
a one-element tuple whose only element is the string `a", "b`.
