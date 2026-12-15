------------- MODULE issue376_arg_order_stest --------------

\* L says that v is eventually <<1, 2>>, and Bad says that v is
\* eventually <<2, 1>>. A behavior with v = <<1, 2>> forever satisfies L
\* and refutes Bad.

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a, NEW b, a = 1, b = 2
           PROVE  <>(v = <<a, b>>)
OMITTED

LEMMA Bad == ASSUME NEW b, NEW a, b = 1, a = 2
             PROVE  <>(v = <<a, b>>)
BY L

(*-------------------------- TLC counterexample ---------------------------*)

Init == v = <<1, 2>>
Next == UNCHANGED v
Check == <>(v = <<1, 2>>) => <>(v = <<2, 1>>)

============================================================

---- CONFIG issue376_arg_order_stest ----
INIT Init
NEXT Next
PROPERTY Check

============================================================
known: https://github.com/tlaplus/tlapm/issues/376
