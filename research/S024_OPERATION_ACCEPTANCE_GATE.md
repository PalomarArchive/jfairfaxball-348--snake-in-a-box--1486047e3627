# S024 — Operation Acceptance Gate (15 December 2026)

## Status
Recovered latest main 803bbcfecdf13c795fc58912ce83e5a0f353b8f8; S023 code 67bffcad2923ad9b3b376d95b32ee3e63655143c and report 4bc20df7db152e322b698febcf5941f4e734fd1d. Target remains unconditional Snake240.snake_9_upper, <=240 edges (241 vertices). Source repair commit 4456495bf6092115304f8c36b7d942a6a57548c3; no kernel acceptance claimed until exact CI succeeds.

## Recovered completed runs
- 49646707957: geometry 152908043593 FAILED in Actual profile realization; prefix, shell, pooled moments, fifth moment and global sum all passed. Full 79,014-character geometry log recovered. Arithmetic 152908044253 SUCCESS, full 25,189-character log recovered.
- 49646707761: certification 152908270071 FAILED at Full Lake build including independent Solution; independent headline axiom audit and Comparator skipped. Full 87,544-character log recovered. Checkout pin 67bffcad2923ad9b3b376d95b32ee3e63655143c; Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 verified in logs. Both failed logs identify the same three direct Profile errors.
- S023 lines 3548 (omega cannot connect local D card to snakeDirs sdiff cardinality), 3844 (remaining propositional membership implication), 4400 (omega fails natural-cardinality/integer-budget bridge). Error-recovery sorryAx propagates through pure_fibre_card, pure_column_hits_le_two, column incidence, target counts, endpoint recovery, regular fibres and actualClosure_sum. No evidence of a genuine mathematical counterexample.
- Owner_port_spec/count, owner_square_fibre_cap, owner_port_mass_sum, owner_local_pack, actualG1234_sum, actualG5_sum, pure_dirs_triple, pure_four_overlap, pure_double_column_path, pure_double_cols_le_two, actual_gap_from_batch, no242_of_structural_sums, rootBatch and upper_of_no242 report only propext, Classical.choice, Quot.sound in recovered logs. This is declaration-level evidence, not a successful complete module or headline.

## S024 source repair
One source commit 4456495bf6092115304f8c36b7d942a6a57548c3, only formal/Snake240Profile.lean changed. In pure_fibre_card explicitly type the subset cardinality and use transitivity with sDeg <=5. In pure_column_hits_le_two close the leftover propositional implication with tauto. In pure_regular_fibre_bound introduce explicit cast-equality iff lemmas, split on the three cardinalities and use exact_mod_cast, rather than asking omega to connect differently normalized local lets. No changes to degree-three multiplicity two, degree-two uniqueness, numerical capacities, arithmetic, theorem statements or Solution. Source contains no intentional sorry/admit/native_decide. Solution imports Profile, AllDegrees and Prefix, obtains actualG1234_sum, actualG5_sum and actualClosure_sum and passes them to no242_of_structural_sums with rootBatch, then upper_of_no242. Full acceptance remains pending.

## New exact-SHA CI
- 49649149558 bounded geometry 152916807845 and arithmetic 152916808381 in progress when inspected.
- 49649149566 full certification 152916808343 in progress when inspected.
- Do not cancel either with speculative pushes; documentation changes use [skip ci]. Both run at 4456495bf6092115304f8c36b7d942a6a57548c3. Local Lean/Lake unavailable; container cannot resolve github.com. Remote CI must establish acceptance; no claim of completed new results.
- Require successful full Lake build, independent audit of headline axioms, official toolchain Comparator with bundled NanoDa and con-ron. Only propext, Classical.choice, Quot.sound. No extra axioms, sorry/admit/native_decide in Solution closure. Preserve S009 a37d1a4d8ea82c0504073df1041f7e200c77c974, S005 <=241 fallback and S014 e8843204be3409642b376b8562966514b4faca91. No further bound reduction, lower-bound construction, external submission/contact or owner licence decision.

## Follow-up within S024
Arithmetic 152916808381 completed SUCCESS; retrieved 25,189-character log, independent Python and JS exact checkers agree on 31,454 profiles and margin 5500. Geometry and full certification still active at last inspection. GitHub repository metadata reports visibility PRIVATE; exact SHA is immutable but not public. No visibility change or licence decision made. Public release requires owner-controlled decision after verification.
