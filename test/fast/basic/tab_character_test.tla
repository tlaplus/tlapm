---- MODULE tab_character_test ----

	(* This line contains a tab character,
in order to test that `tlapm` will exit
with a message that informs about the
presence of the tab character. *)

===================================
\* SANY accepts TAB characters, counting them to the next multiple of 8
\* columns
parser: tlapm
result: 3
stderr: Unexpected TAB character.
stderr: TLAPS does not handle TAB characters in source files.
