------------- MODULE issue376_flex_var_identity_stest --------------

\* Let x and y start at 1, let x stay 1, and let y become 0. The
\* assumptions hold and the conclusion fails.

VARIABLES x, y

THEOREM ASSUME x = y, [](x = 1) PROVE [](y = 1)
OBVIOUS

=====================================================================
