---- MODULE coalescing_escaped_quotes_box_smt_stest ----
EXTENDS TLAPS

VARIABLE x

THEOREM BoxImplication == [](x = <<"a", "b">>) => [](x = <<"a\", \"b">>)
BY SMT

(*-------------------------- TLC counterexample ---------------------------*)

Init == x = <<"a", "b">>
Next == UNCHANGED x
Check == BoxImplication!:

=============================================================================

---- CONFIG coalescing_escaped_quotes_box_smt_stest ----
INIT Init
NEXT Next
PROPERTY Check

=============================================================================
flags: --parser sany

Let x = <<"a", "b">> in every state.  Substituting for x gives

  [](<<"a", "b">> = <<"a", "b">>) => [](<<"a", "b">> = <<"a\", \"b">>)

The antecedent holds.  The consequent equates a two-element tuple with
a one-element tuple whose only element is the string `a", "b`.
