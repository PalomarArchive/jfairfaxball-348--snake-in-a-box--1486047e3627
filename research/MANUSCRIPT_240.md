# A 240-edge upper bound for snakes in Q9 — research manuscript

**Current status:** unconditional Lean theorem internally certified at 4456495bf6092115304f8c36b7d942a6a57548c3, run 49649149566. Full Lake, independent headline axiom audit, Lean, NanoDa and con-ron passed. The historical sections below retain their contemporaneous status; see S025 and S026 for current evidence. Independent human review and Palomar registration are not claimed.

## Claim and proof architecture
Let p: Fin(L+1) -> (Fin 9 -> Bool) be injective, with Hamming distance one exactly at consecutive indices. Claim L <= 240. Exclude 242-vertex prefixes; a longer path restricts to such a prefix. Let S be that prefix and T its complement. Use complement degree r, sorted neighbouring degrees K, endpoint marks e, q and t as in pinned S009. Derive pooled moments (270,734,16,240,172) for (1,r,e,q,M), M=(r-2)(r-3)-t. The new shell specialization targets the first four. For the fifth use the upstream square moment and the identity (r-2)(r-3)=m(m-1)-12m+42 for m=9-r; check conventions and coefficients against S009 before formalizing. The upstream identity gives eightF5 = 2 sum m(m-1) - 18368, hence sum M = 9184 - 12*1696 + 42*270 = 172. S016 kernel-checks pooled_M with explicit shell hypotheses and the conditional sum_dual; actual prefix linkage remains open.

Establish the local balance 2q=2(9-r)-e-r(10-r)+sum K-2t; forest and mark constraints bound q and e. Establish the degree-two and complement ownership filters; prove G1–G5 via shared-opposite packing, and the five interval cuts via the square-port counts. The pure three-face transport, endpoint exceptions and four-direction overlap yield closure capacity at most 2. Prove each geometric implication and its translation to localOK, not simply assume a profile model.

## Exact certificate
The S009 local score gap is nonnegative for every admissible profile; the edge-weight term cancels by antisymmetry when summed over the complement graph. Global moment score is at least 5940, while closure score at most 220*2=440. Contradiction margin 5500. Three independent exact programs reproduce:
| r | profiles | minimum gap |
|---|---:|---:|
|1|7|0|
|2|67|0|
|3|334|0|
|4|978|0|
|5|2229|620|
|6|4370|1300|
|7|7300|0|
|8|8383|0|
|9|7786|1795|
Total 31454; ten negative unfiltered profiles are excluded by admissibility. No global snake enumeration. S014 proves membership and batch decomposition in Lean, all finite roots are now verified; actual profile extraction and global linkage remain open.

## Provenance and reproducibility
S009 pin a37d1a4d8ea82c0504073df1041f7e200c77c974; read original report/handover for exact definitions, geometric arguments, coefficients and five cuts. Credit Hashimoto (DOI 10.5281/zenodo.24916160) and Leaps in Bounds (pinned ebb66e3571adc454b22da5ad4ee391ac09704bf2) for prior shell and degree-two geometry. Distinguish S009 shared-opposite packing and triple/four-set closure relative to inspected work; novelty review remains open. Lean proof to be released only after end-to-end checks, owner licence decision and independent review. No external submission authorized.


## S015 checkpoint (15 December 2026)
S014 runs 49606860293 and 49606860391 succeeded at e8843204be3409642b376b8562966514b4faca91. The combination job kernel-checked rootBatch and universal_gap with permitted standard axioms; prefix and pooled first four moments passed Lake. S015 stages committed degree sources and Lake targets, fifth moment and conditional global sum bridges, pending fresh CI. Graph-to-profile geometry and complete headline remain open. See [S015](S015_OPERATION_GEOMETRY_BRIDGE.md) and NEXT.md. No new bound or external acceptance.


## S016 checkpoint (15 December 2026)
S015 run 49612575813 arithmetic succeeded (three exact checkers and generator byte equality); geometry failed in Moment/Sum after successful prefix and shell. S016 implementation d28dab0fd585ae22859df302a0cb72afc34cbf88 repairs those modules and stages endpoint parity, mark <=1 and non-isolated complement lemmas. S016 run 49613904081 completed success for both jobs at d28dab0fd585ae22859df302a0cb72afc34cbf88. Geometry 152790409618: prefix, Shell, Moment and Sum built successfully; endpoint_parity, endpoint_mark_le_one, complement_degree_pos, emptyPairs_partition_count, squareCount_eq_unordered, two_mul_squareCount, sum_squareCount, falling_shell, pooled_M, sum_edge_cancel and sum_dual all reported only propext, Classical.choice, Quot.sound. Arithmetic 152790410335 passed all checker, pilot, and generated-source comparison steps. These are verified components, not a proof of the unconditional headline. Index-based q cap and directional incidence proof route documented in [S016](S016_OPERATION_LOCAL_GEOMETRY.md). Full geometry and unconditional headline remain open; no external acceptance.


## S017 checkpoint (15 December 2026)
S016 exact-SHA success reconfirmed. S017 implementation 543fa72c15ba0880f2d4b73060f7736f125c43aa stages pooled_all_moments, actual sorted complement-neighbour profiles, mapped sums, actual edge cancellation and square-port symmetry. Focused CI run 49615424176 geometry 152795927100 pending at closeout, arithmetic 152795929902 skipped intentionally; new declarations are not yet kernel-certified. [S017 report](S017_OPERATION_PROFILE_REALIZATION.md) records a shorter adjacent-leaf exclusion by a closed S subset of at most 72 vertices (paper-level), remaining geometry and exact verification gaps. No headline, Comparator or external acceptance. S009 and S005 unchanged.

S017 run 49615424176 geometry 152795927100 completed SUCCESS at 543fa72c15ba0880f2d4b73060f7736f125c43aa; logs pin SHA and show Lake build success (2766 jobs, 18:31:07Z). pooled_all_moments, profile_perm, profile_length, profile_mem, profile_multiplicity, profile_sorted, profile_map_sum, actual_edge_cancel, squarePorts_flip all report only propext, Classical.choice, Quot.sound. Arithmetic 152795929902 intentionally skipped. No rerun needed for unchanged code. Actual profile multiplicity-to-filtered-finset count and ks specialization, remaining geometric inequalities, headline, full Lake build and Comparator remain open.


## S018 checkpoint (15 December 2026)
S017 exact-SHA geometry success reconfirmed. S018 corrected implementation 500496797c81a01e97c5475937271f221854b1c5 adds actual multiplicity/cardinality, degree-sum and directional overlap/square incidence proofs in Snake240Profile.lean. Geometry run 49617991263 job 152805248552 in progress at inspection, arithmetic 152805251082 skipped; initial run 49617876141 cancelled. No new declarations certified until exact-SHA log check. [S018 report](S018_OPERATION_DIRECTIONAL_INCIDENCE.md) gives next balance and subset incidence route. q range, adjacent leaves, balance, nonleaf and interval cuts, structural owner/transport geometry, actual localOK, headline, full Lake build and Comparator remain open. S009/S005 unchanged, no external acceptance.

S018 run 49617991263 geometry 152805248552 completed SUCCESS at 500496797c81a01e97c5475937271f221854b1c5. Logs pin SHA and show Lake build success (2766 jobs, 18:43:39Z). count_indicator reports propext and Quot.sound; profile_count_card, profile_ks, profile_count_directional, squarePorts_inter, squarePorts_overlap and squarePorts_sum report only propext, Classical.choice, Quot.sound. exteriorDirs_card compiled in the same module. Arithmetic 152805251082 intentionally skipped. Initial run cancelled; no rerun of full arithmetic matrix. These seven audited declarations are now verified, not merely staged; local balance, q cap, adjacent-leaf exclusion, nonleaf and interval inequalities, structural geometry, headline and Comparator remain open.


## S019 checkpoint (15 December 2026)
S019 implementation 269391de3fa1305554d52282385db9748cfc8422 stages nine audited actual directional-incidence declarations including actual_directional_balance and squarePort_nonleaf in Snake240Profile.lean. Initial 250ce379b99440907055d70c173d50caeee5730d run 49621918144 geometry 152819235600 cancelled; arithmetic 152819235954 succeeded. Latest run 49622040715 geometry 152819864355 and arithmetic 152819863008 in progress at inspection. No new Lean declaration certified yet. The geometry-only message token did not match the existing S017 profile gate, so the small arithmetic smoke job was inadvertently repeated; no full degree matrix rerun requested. No headline or Comparator. S009 and S005 unchanged. See [S019 report](S019_OPERATION_INCIDENCE_CLOSURE.md).

## S020 endgame checkpoint (15 December 2026)
[S020 report](S020_OPERATION_ENDGAME.md): bulk implementation c8d0f715596db4e35c47ef399d843e63dbc6520f stages ordinary profile admissibility, active-direction q cap, degree-two owner geometry and A endpoint injection, marked C exclusion, generic interval cuts, pure-source laterals and triple-family cap, plus a conditional final interface naming all six remaining structural sums. Run 49627084754 geometry 152837735358 FAILED at profile step (prefix, shell, moments, sum succeeded), arithmetic skipped. Individual permitted-axiom reports are not a complete successful module build; last fully successful profile checkpoint remains S018. Latest fixes await CI. Remaining G1–G5 shared-opposite packing and pure closure transport/exception counting, successful compilation, unconditional headline, full Lake and Comparator. No change to S009/S005 or arithmetic matrix; no external submission, no licence decision. See NEXT.md.


## S021 structural-lock checkpoint (15 December 2026)
Code pin `8b9284939a134661f4576cfb87a03d30561610c1`. S020 conditional contradiction, local admissibility, and interval interface now report permitted axioms in exact run 49631064913, geometry 152851972320, despite overall failure. Individual S021 companion, shared-base, pure target, isolated capacity, finite transport and diagonal-hit lemmas report permitted axioms. G1–G4 joint owner packing and global transport, G5 explicit indicator repair, and back-port isolation are staged; full global cuts not yet certified. Remaining closure: column forest and endpoint injection, four-set transport and exact sum; then unconditional Solution, full Lake and official Comparator. See [S021 report](S021_OPERATION_STRUCTURAL_LOCK.md) for precise logs. S009 and S005 unchanged.


## S022 — Final Assembly (2026-12-15)
At code checkpoint `22b03643d6218e81a1738652b58ad05c55b40eb7`, all six structural sums and independent unconditional Solution have source-level proof candidates. S021 owner-cut errors repaired in source; closure uses isolated triples, four-set overlap, double-column index capacity, degree-three endpoint injection, and exact transport. Full kernel/axiom/Comparator verification pending; no certified headline claim. S009, S005 and S014 arithmetic preserved. See [S022 report](S022_OPERATION_FINAL_ASSEMBLY.md).


## S023 — Kernel Acceptance (15 December 2026)
Bulk compiler repairs at `67bffcad2923ad9b3b376d95b32ee3e63655143c`. Prior geometry run 49644797261 failed; full run 49644883549 cancelled before axiom audit and Comparator. New bounded run 49646707957 arithmetic passed; geometry and full run 49646707761 pending at report. All six sums remain source candidates until successful module and independent Solution build. No certified headline or external acceptance. S009, S005 and S014 unchanged. See S023_OPERATION_KERNEL_ACCEPTANCE.md and NEXT.md.


## S024 — Acceptance Gate (15 December 2026)
Recovered S023 exact CI: arithmetic succeeded; geometry 49646707957 and full certification 49646707761 failed at the same three Profile sites (3548, 3844, 4400); independent headline audit and Comparator skipped. Owner packing and G1–G5 report permitted axioms, but module certification failed; downstream closure recovery sorryAx is not permitted. S024 source commit `4456495bf6092115304f8c36b7d942a6a57548c3` patches all three direct errors without altering mathematical bounds or assumptions. Exact new bounded run 49649149558 and full certification run 49649149566 in progress at inspection. Unconditional 240-edge theorem is NOT yet kernel-certified. Preserve S009, S005 and verified S014 arithmetic. See [S024 report](https://github.com/jfairfaxball-348/snake-in-a-box/blob/main/research/S024_OPERATION_ACCEPTANCE_GATE.md) and NEXT.md.


## S025 — Final Kernel Gate (15 December 2026)
Bounded run [49649149558](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149558) completed successfully at proof-source `4456495bf6092115304f8c36b7d942a6a57548c3`: all six structural sums compile, and the five bridge/assembly declarations audited in the geometry log report only propext, Classical.choice, Quot.sound. Arithmetic reproduced 31,454 profiles and margin 5,500. Full certification run [49649149566](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149566) remains active at inspection; headline build, independent axiom audit and Comparator acceptance not yet established. No proof-source changes, no new bound, no publication or licence decision. See [S025 report](https://github.com/jfairfaxball-348/snake-in-a-box/blob/main/research/S025_OPERATION_FINAL_KERNEL_GATE.md) and NEXT.md.


## S025 final acceptance (15 December 2026, 21:53 UTC)
**Unconditional theorem internally certified:** `Snake240.snake_9_upper`, every induced path in Q9 has at most 240 edges (241 vertices). Accepted immutable proof-source SHA: `4456495bf6092115304f8c36b7d942a6a57548c3`. [Full certification run 49649149566](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149566), job 152916808343, completed SUCCESS. Complete 139,833-character log (1554 lines) retrieved; exact checkout SHA, Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 confirmed. Full Lake build: 2801 jobs, success at 21:27:19 UTC. Independent headline audit at 21:27:27: exactly propext, Classical.choice, Quot.sound, no other axiom. Comparator: con-ron accepted 14868 declarations (--verified) at 21:37:29; NanoDa accepted at 21:42:26; Lean default kernel accepted at 21:53:02; final message “Your solution is okay!”. [Certification log artifact 16932384882](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149566/artifacts/16932384882), SHA256 13842315b6158ce92d61695ea8da5567e97425a48fed5a8ffdbbdcdc6af89767. Bounded run 49649149558 also passed at same SHA. No further mathematical repairs required. This is successful internal multi-kernel certification, not external registry or human acceptance. Repository remains private; release, licence, submission and updated novelty claims require owner review. S009/S005/S014 preserved.
