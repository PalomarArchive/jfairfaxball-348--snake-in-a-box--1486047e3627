# Snake240 — formal proof

We prove that every induced path in the nine-dimensional hypercube Q9 has at most 240 edges (241 vertices). The argument excludes a 242-vertex prefix by complement-shell counting, shared-opposite owner and square-port capacity inequalities, and three-face transport with four-direction closure. An exact integer certificate checks 31,454 admissible local profiles; after antisymmetric edge cancellation, the global lower score 5,940 exceeds the upper score 440. The unconditional theorem Snake240.snake_9_upper is formalized in Lean 4, with only the three standard axioms. The result improves the 247-edge upper bound listed by Leaps in Bounds on 15 December 2026; it does not determine the exact maximum.

## Statement and scope

`Challenge.lean` states the theorem directly for an injective sequence of Boolean 9-vectors with Hamming distance one if and only if the indices are consecutive. The length L counts edges. Its deliberate statement-only sorry is not imported by `Solution.lean`. The Solution proves the identical statement independently, using no custom axioms or external certificate oracle.

## Proof

Restrict any counterexample to 242 vertices. Its complement has 270 vertices. Shell incidence gives the pooled moments (270, 734, 16, 240, 172); local degree, neighbour-degree, endpoint and square data obey balance and admissibility. Shared-opposite owner separation and joint port capacities supply G1–G5; square interval cuts, pure three-face transport, endpoint exceptions and four-direction overlap supply the closure bound. The six actual structural sums are derived in Lean from the geometry of the path, not assumed.

The exact S009/S014 local integer dual is checked for 31,454 profiles (degree counts 7, 67, 334, 978, 2229, 4370, 7300, 8383, 7786). Antisymmetric edge terms cancel globally; the resulting lower score 5940 is strictly greater than 440, with margin 5500. This is finite local arithmetic, not exhaustive global path search. See [manuscript](../research/MANUSCRIPT_240.md) and [S009](../research/S009_OPERATION_JOINT_FACE_CLOSURE.md).

## Reproduce

From the repository root, with elan and Linux tools installed:

```sh
cd formal
lake exe cache get
lake build
lake comparator --config comparator.json
```

The existing [certification workflow](../.github/workflows/s022-final.yml) additionally imports Solution in a separate audit file and enables the bundled NanoDa and con-ron kernels in a temporary Comparator configuration. The [official predictive preflight](../.github/workflows/s026-palomar-preflight.yml) checks the repository snapshot against pinned PalomarSubmission policy. The committed config permits only propext, Classical.choice and Quot.sound. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and all transitive revisions are fixed by lean-toolchain and lake-manifest.json. Do not regenerate the manifest for this release.

[Certified proof-source](https://github.com/jfairfaxball-348/snake-in-a-box/commit/4456495bf6092115304f8c36b7d942a6a57548c3), [successful full run](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149566), [artifact](https://github.com/jfairfaxball-348/snake-in-a-box/actions/runs/49649149566/artifacts/16932384882). Internal verification is not independent human review or registry acceptance.

## Provenance

John Fairfax-Ball directed the research and maintains the substantive formalization. AI agents assisted discovery, formalization, debugging and audits; costs were not tracked. S009 is the original proof checkpoint. Credit Katsutoshi Hashimoto ([DOI](https://doi.org/10.5281/zenodo.24916160)) for overlapping complement-shell, endpoint and square geometry and Daniel Munro / Leaps in Bounds for incorporated MIT-licensed formal modules (upstream pin ebb66e3571adc454b22da5ad4ee391ac09704bf2; [complete MIT notice](LeapsInBounds/UPSTREAM_LICENSE.txt)). See [prior-art comparison](../research/PRIOR_ART_HASHIMOTO.md). The project is Apache-2.0; upstream notices and dependency licences remain applicable. No claim is made to have determined s(9), independently established priority, or obtained human peer review.
