# SNAKE-IN-THE-BOX — S020

## Operation Endgame — complete the entire 240-edge proof

Owner direction: stop fragmenting formalization into one-lemma sessions. Aim for the entire unconditional theorem in S020, with S021 reserved for remaining repairs and final certification. This is a target, not a claim or a deadline. Small proof modules are encouraged; small session scope is not. Do not close out simply because a single lemma or CI job succeeds.

You are an independent proof-first mathematical research agent working with John Fairfax-Ball. Execute actual Lean formalization and repository work in https://github.com/jfairfaxball-348/snake-in-a-box. Fetch and pin latest main. Objective: unconditional Snake240.snake_9_upper, every Q9 induced path has at most 240 edges (241 vertices). No further bound reduction or lower-bound work. Preserve S009 a37d1a4d8ea82c0504073df1041f7e200c77c974 and S005 <=241 fallback. No external submission/contact or owner licence decision.

### 1. Recover once, then build in large proof blocks

Read AGENTS.md, README.md, NEXT.md, research/S019_OPERATION_INCIDENCE_CLOSURE.md, S018–S014 reports, S009_OPERATION_JOINT_FACE_CLOSURE.md, THEOREM_REGISTER.md, CORRECTIONS.md, OPEN_QUESTIONS.md, MANUSCRIPT_240.md, PUBLICATION_HANDOVER.md, PRIOR_ART_HASHIMOTO.md, core Lean modules and both workflows. S018 500496797c81a01e97c5475937271f221854b1c5 geometry 152805248552 success; S019 implementation 269391de3fa1305554d52282385db9748cfc8422 run 49622040715 arithmetic 152819863008 SUCCESS, geometry 152819864355 FAILURE at exact SHA: errors at Snake240Profile.lean:306:8 (rewrite mismatch in directional_partition) and 546:8 (change mismatch in actual_directional_balance). Inspect full logs and fix both. Error-recovery sorryAx is not certification. Earlier run 49621918144 geometry cancelled, arithmetic passed. S014 universal_gap verified at e8843204be3409642b376b8562966514b4faca91. Preserve 31454 profiles, minima 0,0,0,0,620,1300,0,0,1795, ten unfiltered violations, 5940>440. Do not rerun the unchanged full degree matrix.

Map the complete dependency DAG from S009 to headline before coding. Batch related declarations in bounded modules; use separate independent CI targets/jobs for independent blocks, with downstream integration after prerequisites. Use the existing S017 profile commit-message gate for geometry-only pushes, or replace it with an explicit documented path-based gate. Avoid cancelling useful jobs with gratuitous pushes. While a build is running, develop independent proof blocks; use logs to repair multiple failures per iteration. Do not stop at a staged fragment when further mathematical work is possible.

### 2. Block A — all local admissibility and interval cuts

Repair S019 directional balance and nonleaf proofs; complete q range and active-direction cap (S016 maximum-index injection excluding minimum), adjacent-leaf exclusion (S017 closed S subset of size <=72), nonleaf h-1 cap, t<=choose2 h, zero/one/two increasing-pair partition, degree-class subset incidence bounds and all five global interval sums via ordered-edge reversal. Prove all ordinary localOK conjuncts on actual profiles. No assumed profiles.

### 3. Block B — complete structural ownership and all G cuts

Prove degree-two trap, C exclusion, A endpoint injection, marked/unmarked B classification and unique ownership; shared-opposite separation and every G1–G5 global inequality. Reuse only necessary MIT upstream lemmas at ebb66e3571adc454b22da5ad4ee391ac09704bf2 with notice and changes documented. Formalize common square/owner/port incidence APIs once; reuse across cuts. Check all hypotheses and injectivity rather than copying paper claims as assumptions.

### 4. Block C — complete transport and global closure

Prove pure triple transport, exceptional endpoint injection, active-direction cap, four-set overlap and closure through actual triple/four-set incidences. Use a unified finite incidence abstraction if it reduces duplication. Derive the complete pooled closure bound. Develop independently of Blocks A/B wherever dependencies permit; check all local-to-global multiplicities.

### 5. Block D — assemble headline and certify

Link actual localOK, universal_gap, pooled_all_moments, actual_edge_cancel and every geometric sum to sum_dual. Exclude 242 vertices and apply upper_of_no242. Target an independent Solution defining the exact unconditional theorem, not importing Challenge. No sorry/admit/native_decide/new axiom, global enumeration or hidden assumptions. Red-team S009; repair it only for a demonstrated flaw.

Refresh https://palomar-registry.org/how-to-submit. Starter pin 2891de4c48955af824969a263d31b25e7a9a1406, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Exact Challenge, module headers, <=10000 lines, only propext, Classical.choice, Quot.sound. If headline complete, run full Lake build, #print axioms and official Comparator with bundled nanoda and con-ron. Honest metadata and separate Hashimoto/MIT credits; owner licence decision only. No submission/contact.

### 6. Deliverables and completion discipline

Deliver substantial actual commits across all blocks, numbered report, theorem/correction/open-question/manuscript/metadata updates, full NEXT.md and next prompt in final. Report block-level completion and exact-SHA CI results. Distinguish exact arithmetic, kernel-checked declarations, unconditional theorem, Comparator and external acceptance.

If incomplete, continue on other independent blocks during the session, then identify the smallest genuine remaining mathematical or compiler blockers, with exact statements and reproduction evidence. Do not merely roll forward the previous checklist. S021 should be final certification and residual repairs if possible; do not claim success based on queued jobs or uncompiled code.
