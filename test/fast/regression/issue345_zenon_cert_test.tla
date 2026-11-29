---- MODULE issue345_zenon_cert_test ----

\* https://github.com/tlaplus/tlapm/issues/345#issuecomment-7180830899
\*
\* This lemma is false. Zenon 0.8.4 still emits a proof of it. With -C,
\* Isabelle rejects that proof, and tlapm must treat the obligation as
\* failed: no "All N obligations proved" summary, a non-zero exit, and no
\* successful fingerprint for the rejected proof (a later run must not
\* replay it from the cache).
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
command: rm -rf cert345.cache
command: mkdir cert345.cache
command: ${TLAPM} --threads 4 --cache-dir cert345.cache -C ${FILE} >cert345.cache/out 2>cert345.cache/err; echo $? >cert345.cache/ec
command: ${TLAPM} --printfp cert345.cache/issue345_zenon_cert_test.tlaps/fingerprints >cert345.cache/fp 2>>cert345.cache/err || true
command: cat cert345.cache/err >&2; cat cert345.cache/fp; ec=`cat cert345.cache/ec`; rm -rf cert345.cache; test "$ec" -ne 0
stderr: rejected the proof of obligation
nostderr: All [0-9]+ obligations? proved
stdout: Fingerprints version
nostdout: status = RSucc
