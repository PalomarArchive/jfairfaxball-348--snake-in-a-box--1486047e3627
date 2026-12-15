# S014 — Operation Kernel Closure (15 December 2026)

## Outcome and scope
S009 <=240 candidate preserved, S005 <=241 fallback preserved. No further bound reduction, no external contact/submission. Latest starting SHA 8e43a466eed85ddcc9e72e2c671a8b42b9edc7ac; S009 pin a37d1a4d8ea82c0504073df1041f7e200c77c974. External Leaps in Bounds record remains 191–247. **Arithmetic semantic bridges and pilots passed Lean; headline not proved in Lean; geometry and complete arithmetic remain open.**

## S013 run evidence
Run / tested commit / job / observation:
- 49600695833 / 4a05b441d33bb24a8babf70c0e92a55445014396 / 152742864209 / exit 143, shutdown 17:31:25Z.
- 49601363940 / 9cf6bc162e5db7aac4192b174629149f73005ae0 / 152745287941 / exit 143, shutdown 17:29:52Z.
- 49601313888 / ff5c0e70272edcd663170176c1bbe32346bdb64f / 152745104491 / exit 143, shutdown 17:32:44Z.
- 49601357696 / 7dc1fd18a60f16de532a60b091756be0bb6d74b3 / 152745263764 / exit 143, shutdown 17:30:54Z.
- 49601300437 / 5e25f6095573207ffb808f3061a5aae0ff9d57cc / 152745057227 / exit 143, shutdown 17:33:38Z.
- 49601292421 / d43699499ffe9e8dc6678c5438a9dd739df4634f / 152745029599 / exit 143, shutdown 17:33:19Z.
- 49601286544 / 9e601aa4989fb3a7605d88d81e677c7d916e85d3 / 152745005288 / exit 143, shutdown 17:33:05Z.
- 49601307903 / ea59c7f5e2bdf9814e9a8c3cb49ac0aedd14cb20 / 152745082432 / earlier snapshot still in progress; kernel step failure indicated, no passed conclusion inferred.
Seven retrieved failure logs show independent JS/Python pass, Lean 4.36.0 installed, then runner shutdown during Lean. No demonstrated OOM, timeout, false statement, or successful kernel compilation. Old log artifact steps skipped; canonical job logs at https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/ RUN ID /job/ JOB ID (remove spaces).

## S014 actual builds
- bd8ec08a9506ab8c727c02d0479ed80673bae259, run 49604969571, arithmetic job 152758266194: core failed (reserved identifier, rewrite and lemma names), 1.01s; geometry 152758266972: cache path invalid. Artifacts 16911861864, 16910212729. Neither mathematical refutation nor timeout.
- 5047c379078cb2594b6ea42ae8bc077a0c55f0b2, run 49605310761, arithmetic 152759490511: one remaining Bool reflexivity goal after rewrite, 1.29s; artifact 16911965762. Corrected below.
- **61d1d06bcdbc1bc252c59b2167e9ed847d08efdb**, run [49605792556](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49605792556), arithmetic job [152761230026](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49605792556/job/152761230026): completed success. Core 1.18s, peak 749096 KiB; pilot 0.98s, peak 732588 KiB. All three independent exact checkers pass. Axiom reports limited to permitted standard axioms. Geometry job 152761230546: cache success (1367 files), prefix elaboration failed at Fin.val congrArg domain inference; interior_neighbors independently reported permitted axioms. Pooled shell target skipped. Geometry artifact 16910723070. This session's final patch explicitly types Fin.val in prefix proof; its next build is not claimed passed.

## Exact arithmetic and proof decomposition
All external checkers agree: 31454 profiles, degree counts [7,67,334,978,2229,4370,7300,8383,7786], minima [0,0,0,0,620,1300,0,0,1795]; zero admissible violations; 5940 > 440, margin 5500. Unfiltered diagnostic 61271 profiles, ten violations; never substitute it for admissible profiles. 
Lean formulae unchanged. SortedFrom encodes sorted bounded neighbours. multisets_complete inductively includes every sorted list. batchStep combines every next-key branch with membership proofs. gap_mem_checks establishes the actual local score is present from e=0/1, q Nat range, localOK and balance. gap_of_root_batch yields nonnegative gap for every such profile. edge_antisymmetric and globalContradiction compile. Full degree1/2 and one degree9 tail passed kernel; no full degree3–9 result yet. Staged deterministic generator caps leaves at 64 candidate multisets (not 64 actual profiles), uses decide +kernel, recursively assembles each degree with batchStep; separate degree matrix and final root/universal_gap build. Generated source is untrusted until Lean checks it. The full-batch workflow is new, not a retroactive pass.

## Geometry
Vendored verbatim MIT upstream statement, HypercubeShell, HypercubeF1Cuts at ebb66e3571adc454b22da5ad4ee391ac09704bf2, licence notice preserved; no root licence selected. New prefix reduction and interior-index lemma; new pooled_first_moments specialization for (270,734,16,240), not yet compiled. Remaining: sum M=172, endpoint parity and local balance, q forest, complement ownership, degree2 trap, A injection, marked/unmarked B, shared-opposite separation G1–G5, pure triple transport/endpoint exceptions, four-direction overlap and closure capacity, port bounds/five cuts, sorted actual profile bridge, global cancellation and contradiction. No geometry is assumed in headline. See manuscript draft for exact dependency path. No flaw in S009 established by these CI failures; full mathematical audit remains open.

## Release
Palomar instructions refreshed; template pinned 2891de4c48955af824969a263d31b25e7a9a1406. Toolchain Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Selected formal/ package, root licence still needs owner authorization; no Solution yet, Challenge placeholder unchanged. Draft metadata deliberately not submission-ready. Official Comparator and independent nanoda/con-ron not run. No acceptance. Credit Hashimoto and upstream shell/degree2; relative S009 contributions are shared-opposite packing and triple/four-set closure; no sweeping novelty claim.

## Closeout CI snapshot
Committed implementation and S015 handover at e8843204be3409642b376b8562966514b4faca91. New runs [49606860293](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49606860293) (typed prefix fix; arithmetic 152765077097 in progress, geometry 152765077631 queued) and [49606860391](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49606860391) (degree batch matrix; degrees 3,4,5 in progress, 6–9 queued) observed, no conclusions yet. Earlier geometry run 49605310761 job 152759491340 ended cache failure; old run 49601307903 remained in progress at closeout. No obsolete reruns requested. This documentation-only follow-up does not trigger a new build.
