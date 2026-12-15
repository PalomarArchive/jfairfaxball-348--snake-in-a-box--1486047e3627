# Publication handover — frozen S009 candidate (15 December 2026)

Candidate theorem: every induced path in Q9 has at most 241 vertices, i.e. s(9)<=240 edges. External record as refreshed: 191–247, upper 247 Lean proof. Neither external acceptance nor a Lean kernel proof of 240 exists in this repository as of S009. The 7-edge reduction is relative to that recorded upper, subject to independent verification and prior-art review. S005 <=241 is fallback, not a separate necessary theorem for S009.

## Minimal proof dependency chain

S009 report is a self-contained compressed reconstruction. Required: induced path/prefix convention; boundary, square and local balance moments; complement component ownership and forest cap; degree-two trap, A<=2, marked/unmarked B geometry, C=0 and unique square ownership (S004/S005/S007); new shared-opposite owner separation and four global packing cuts, degree-two companion injection; S007 three-face transport and endpoint exceptions plus S009 four-direction overlap; five square-edge interval inequalities and local port bounds; exact antisymmetric integer certificate and global sum. S004 W potential, S005 dual, residual 468, high-high charge, exact degree-three pair capacity, full typed-square matching, H and projected E/fibre identities are not required for S009.

## Reproduction

From pinned S009 commit, run:
    node research/verification/verify_s009.js
    python3 research/verification/verify_s009.py
Both standalone, no dependencies outside standard runtimes, no numerical solver. Node 22.16.0 used. 31454 admissible profiles; degree counts 7,67,334,978,2229,4370,7300,8383,7786; min gaps 0,0,0,0,620,1300,0,0,1795. Global 5940 > 440, margin 5500. The JS diagnostic without port filters fails ten local inequalities; those filters have explicit geometric proofs. Do not present this as a Lean run. Fallback checks: node research/verification/verify_s005.js and verify_s006.js. These were executed on fetched source, 122714 scores, 3369 compressed, margin 384611. Preserve exact table and immutable hashes.

## Lean obligations

Formalize hypercube induced paths, endpoint degree and prefix reduction; square incidence bijections and identities; component ownership, q forest and r2 geometry; marked/unmarked owner separation (especially shared companion contradiction and marked case); exact companion injection, port and interval inequalities; pure-source transport, exceptional endpoint injection and four-set counting; profile completeness (sorted multisets with degree bound 9) and exact arithmetic (e.g. decidable check with kernel proof), integer sums. Connect to upstream theorem for longest induced path. No sorry/axiom in claimed theorem. Lean executable absent in S009 environment, no kernel run; S010 must distinguish code from validated theorem. A minimal arithmetic lemma plus a separate geometric formalization is preferable to relying on numerical discovery.

## Prior art and release gate

Live https://leapsinbounds.org/constants/snake-in-the-box-9/ (15 Dec 2026): lower 191 (Orland et al.), upper 247 (pinetail-a, 10 Dec 2026); Hashimoto 248 (7 Dec 2026), DOI 10.5281/zenodo.24916160 full text inaccessible. Upstream recorded blobs: daniel-munro/leaps-in-bounds formal/LeapsInBounds/Proofs/HypercubeF1Cuts.lean 304d8eb7b3a42ee58d38fdbe4250e03b2aab4aad; HypercubeShell.lean 5d0e966b073ec574212f22fa3f06ce63271a2815; ShellLPBounds.lean b09a79f92d51dd3a9f390eb740b0b01087f32744. Credit earlier square moment/eightF5 and local corner geometry; 247 uses shell count, degree moment, C3 and eightF5. Distinct new mechanism relative to inspected certificate is shared-opposite owner separation + triple/four-set closure + exact local dual. Complete prior-art comparison (especially Hashimoto) remains unresolved. Before release: independent fresh proof audit, formal verification, manuscript and reproducibility package, refresh external records, owner approval for any contact/submission. No further bound reduction authorized.
