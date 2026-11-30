---- MODULE issue345_zenon_cert_test ----

\* https://github.com/tlaplus/tlapm/issues/345#issuecomment-7180830899
\*
\* This lemma is false. Zenon 0.8.4 still emits a proof of it. With -C,
\* Isabelle rejects that proof. tlapm must exit non-zero and tell the
\* user to finish the proof with another backend and to report the bug.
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
command: ${TLAPM} --threads 4 --nofp -C ${FILE}; echo $? >cert345.ec
command: ec=`cat cert345.ec`; rm -f cert345.ec; test "$ec" -ne 0
stderr: rejected the proof of obligation
stderr: --cleanfp
stderr: https://github.com/tlaplus/tlapm/issues/new
