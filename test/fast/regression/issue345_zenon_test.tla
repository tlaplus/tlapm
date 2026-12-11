---- MODULE issue345_zenon_test ----

\* https://github.com/tlaplus/tlapm/issues/345
\*
\* This lemma is false. Zenon used to drop the A2 # A case and
\* report success. Check that the obligation fails in Zenon itself.
\*
\* Counterexample: p = TRUE, x = 1, A = {}, B = {1}, C = {},
\* A2 = {1}, B2 = {1}.

EXTENDS TLAPS

LEMMA Bug == ASSUME NEW p, NEW x, NEW A, NEW B, NEW C, NEW A2, NEW B2,
                    p => (B2 = B \cup {x} /\ A2 = A \cup {x}),
                    p,
                    x \in B,
                    C \subseteq B
             PROVE  A2 = A /\ B2 = B
  BY Zenon

====
command: ${TLAPM} --threads 4 --nofp --strict ${FILE}
result: 10
stderr: 1/2 obligations failed
