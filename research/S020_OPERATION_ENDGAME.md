# S020 — Operation Endgame (15 December 2026)

## Objective and provenance

Start main a1fbabeb5b25d861e1ec985d950ad6a3433840cc. Preserve S009 <=240 edges (a37d1a4d8ea82c0504073df1041f7e200c77c974), S005 <=241 fallback, and external record 191–247. No new reduction or lower-bound search, no contact/submission or licence decision. S014 exact arithmetic and generated degree matrix at e8843204be3409642b376b8562966514b4faca91 remain unchanged (31454 admitted profiles, ten negative unfiltered profiles, 5940>440, margin 5500). No full matrix rerun.

## A. Actual profile admissibility and intervals

Repaired S019's two compiler errors: expose directional definitions before disjoint_filter and normalize the expanded directional-balance product. Added nonleaf degree-cardinality identity, per-port min/max bounds, total port sums and square cap; excluded adjacent complement leaves by constructing a closed nonempty S subset with <=180 vertices (coarse count, enough against 242). Active-direction cap maps a base-pair S edge to the larger path index, with the smallest used index omitted and the ordered orientations distinguished; this gives q+1 <= number of active directions for q>0, hence q range and a future bound on isolated ports. This avoids a generic graph forest library.

For every degree class J of the nonleaf directions H, split H into J and H\\J. Symmetric square incidence block counts give mass bounds, including t-choose2(|H\\J|) and t+choose2(|J|). Reversal of an exterior edge preserves its square-port mass, yielding a single actual_interval_cut theorem for all five required pairs, not five unrelated arguments. Added the complete actual_localOK conjunction, including the special r=2 profile filters.

## B. Degree-two geometry and owners

Exposed existing MIT upstream HypercubeF1Cuts local data/proofs (privacy changes only, no changes to proof bodies). Reused degree-two trap, unique opposite corner, endpoint injection and unmarked B geometry. Added actual_A_card and actual_A_sum; unmarked companions (2,4)/(3,3); marked q=0 geometry, C exclusion and (2,3) profile, using the closed four-vertex endpoint chain trap and degree/mark constraints. Marked owner opposite degree >=8 and unmarked >=7. The newly added marked geometry/profile code still requires successful CI. Shared-opposite owner separation and global G1–G5 counting remain missing; do not infer them from local companion profiles.

## C. Closure

Added pure_base_laterals: each internal base S direction of a pure source has exactly two S lateral neighbors among the three exterior directions; this is the required local four-set overlap mechanism. Added generic triple_family_five_cap by counting triple/four-set incidences (at most two triples in any four-set implies at most five triples on five directions). Need instantiate with actual target fibres, prove transport of isolated directions, high target range and exceptional endpoint injection, then actualClosure sum <=2. No assertion that the generic combinatorial lemma alone proves closure.

## D. Final interface

Commit 0e5ed6a4988cb93554ae732dbf41834054deb538 on s020-final-interface adds actual_gap_from_batch (specialization of gap_of_root_batch), exact named actualA/U/Z/B33/G1–G5/Closure weights, and no242_of_structural_sums. The latter explicitly takes the five structural cut sums and the closure sum, and rootBatch proof as arguments. It connects actual moments, local gap, antisymmetric edge cancellation, A sum and all interval cuts to sum_dual. This code is staged, not certified; there is no unconditional headline, no Solution or Comparator result. The six explicit structural sums are the remaining genuine geometric obligations if the staged declarations compile.

## Exact verification chronology

- S019 run 49622040715: arithmetic 152819863008 success; geometry 152819864355 failed two elaboration/rewrite errors.
- bf688069adf77c5dd737644add822654c28ad69b repaired both. Run 49624723253 geometry 152829263057 cancelled by next push.
- b1a7b112bc8d578a5ffa1ff2ccb7a58d6419556a added port bounds, square cap and leaf exclusion. Run 49625083184 geometry 152830691143 failed four elaboration points.
- 5e2b62937d8ae245afdb6154ecf1808bec3768b0 upstream visibility changes; aae6c20fd48b6b89ef3ba54fb2331b085d766128 active cap, A/B and pure base laterals; cc63e8f6362672cd5a92f79d0a88ed0a050589e1 repaired four errors. Run 49625792728 geometry 152833086571 failed parsing duplicate doc comment in upstream module.
- 9558d99c8b2b38f6b2670000be5a4398e8e4a747 interval algebra; ee594fe08087f5dfb2de8b10bd43d20b512da4ce removed duplicate comment. Run 49626253867 geometry 152834760922: upstream shell, moments and sum built successfully; actual profile step failed. Individual axiom reports (not a successful module build) showed only permitted propext, Classical.choice, Quot.sound for actual_directional_balance, actual_port_bounds, actual_port_sums, actual_square_cap, no_adjacent_leaves, degreeTwo_unmarked_q_pos, degreeTwo_corner_square, actual_A_card, unmarked_B_geometry and pure_base_laterals. Eight error locations (932,1172,1220,1221,1234,1293,1372,1375): definitional let mismatch, dependent conditional rewrite, filter cardinality normalization, distributivity, orientation of equality, Boolean guard simplification. No mathematical counterexample was established. Error recovery produced sorryAx for dependent failed declarations; no deliberate proof holes added.
- 29335ab39329127bcea1a8e6dd0dd8c695f8134f marked corner and triple family; 4088633c541fd48b3a30db8b701eb287e16ca5b3 full localOK; 3527ba75a20762df2e81a68e8c5d48c3c875da47 repaired eight reported points and fast-forwarded main. Run 49627084754 geometry 152837735358 in progress at inspection, arithmetic 152837738070 intentionally skipped. Final interface 0e5ed6a4988cb93554ae732dbf41834054deb538 awaits integration CI.
- S018 remains the last fully successful profile module run until superseded by an exact successful S020 run.

## Release gate and limitations

Pinned Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 retained. Palomar requires independent Challenge and Solution, exact immutable public snapshot, allowed standard axioms, module headers, <=10000 lines, official Comparator and honest metadata/root licence. Prior-art Hashimoto comparison and vendored MIT credit preserved. No release or external acceptance. See NEXT.md for S021. Do not treat queued jobs, partial axiom reports or conditional proof interfaces as the unconditional theorem.

## Final CI closeout

Run 49627084754 at 3527ba75a20762df2e81a68e8c5d48c3c875da47 finished FAILURE, geometry 152837735358 (prefix, shell, moments and sum succeeded; actual profile failed). Arithmetic 152837738070 skipped. The repaired active_direction_cap and actual_q_range and new triple_family_five_cap individually printed only the three standard axioms. Remaining errors included a let normalization in portMass_subset_bounds, missing classical adjacency instance, rfl substitutions eliminating names, marked balance/degree coercions, profile_pair length normalization, and localOK casts/Boolean tactic heartbeat. Bulk repair plus final interface committed c8d0f715596db4e35c47ef399d843e63dbc6520f. Exact build success still required. No full new module certification; S018 remains last successful profile build. No new mathematical counterexample identified; proof audit still open. Final interface and six outstanding structural sums documented above.
