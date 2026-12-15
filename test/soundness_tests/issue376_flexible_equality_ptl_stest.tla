---- MODULE issue376_flexible_equality_ptl_stest ----

EXTENDS TLAPS

VARIABLES a, b

\* Start with a = b = 0. In the next state let a stay 0 and b become 1.
\* The initial equality holds, but the next state falsifies [](a = b)
\* at the initial state.
THEOREM (a = b) => [](a = b)
BY PTL

================================================================
