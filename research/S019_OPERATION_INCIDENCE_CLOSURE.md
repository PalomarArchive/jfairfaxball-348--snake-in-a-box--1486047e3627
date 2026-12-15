# S019 — Operation Incidence Closure (15 December 2026)

## Recovered evidence
Pinned main 63a32fe49088bb1b2c8092264f0906f7150e778b. Requeried S018 run 49617991263: geometry success, arithmetic skipped; logs show 2766 successful Lake jobs, all seven audited S018 declarations permitted axioms only. S014–S017 results retained. Exact arithmetic remains 31454 profiles, minima 0,0,0,0,620,1300,0,0,1795, ten unfiltered violations and 5940>440. No new reduction or lower bound.

## Actual implementation and proof route
Initial commit 250ce379b99440907055d70c173d50caeee5730d adds snakeDirs, directional_partition, directional_ks, incidence_indicator, mixedPorts, mixed_row, mixed_transpose and squarePort_nonleaf. Follow-up 269391de3fa1305554d52282385db9748cfc8422 adds snake_layer_degree, snake_layer_pairs, actual_directional_balance and a mixed_row simplification repair. All are actual finite directional sets of G, not hypothetical profile assumptions. No deliberate proof holes or new axiom.

For exterior direction i, partition the S-neighbour directions at flip x i between D=exteriorDirs and J=snakeDirs. Along D, the diagonal returns to x in Y; other directions are either square ports or S laterals. Thus mixed_row gives |M_i|=10-r-k_i+l_i in Int. Transpose mixed incidences by flip_comm and Finset.sum_comm. Along J, count ordered three-S squares with the sigma bijection (diagonal impossible); the S-layer degree sum is 2(9-r)-e by E0_sub and deg_eq. Combine with directional_ks and squarePorts_sum to get 2q=2(9-r)-e-r(10-r)+ks-2t. No truncating subtraction. This is a paper derivation plus staged Lean code, not a verified new theorem. Nonleaf lemma uses the two distinct Y neighbours at each square port.

## Red-team and remaining work
Potential Lean elaboration issues in sum_image, indicator simplification, cast and sigma sums need real compiler feedback; no local kernel test. q range/active cap, adjacent-leaf exclusion, nonleaf cap and choose2 bounds, zero/one/two pair partition, interval sums, all remaining localOK special cases, degree-two trap, C exclusion, A injection, marked/unmarked B classifications and owner uniqueness, G1–G5, pure triple transport and exception injection, four-set closure, actual universal_gap, sum_dual linkage and upper_of_no242 remain open. S017 closed subset proof and S016 max-index proof remain useful. No new S009 flaw demonstrated. No new upstream source incorporated. Not every generated module or both workflows fully re-audited in S019; prior verified arithmetic relied on.

## CI
S019 implementation 269391de3fa1305554d52282385db9748cfc8422 stages nine audited actual directional-incidence declarations including actual_directional_balance and squarePort_nonleaf in Snake240Profile.lean. Initial 250ce379b99440907055d70c173d50caeee5730d run 49621918144 geometry 152819235600 cancelled; arithmetic 152819235954 succeeded. Latest run 49622040715 geometry 152819864355 and arithmetic 152819863008 in progress at inspection. No new Lean declaration certified yet. The geometry-only message token did not match the existing S017 profile gate, so the small arithmetic smoke job was inadvertently repeated; no full degree matrix rerun requested. No headline or Comparator. S009 and S005 unchanged.

## Release
Refreshed https://palomar-registry.org/how-to-submit: exact public SHA, independent Solution, small Challenge, module header and 10000-line cap, standard axioms, pinned manifest, metadata and root licence. Starter pin 2891de4c48955af824969a263d31b25e7a9a1406 retained, Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No full Lake build, headline, independent Comparator or external acceptance. Hashimoto and MIT credits separate, owner licence undecided; no submission/contact.

## Final inspection
Latest run 49622040715 arithmetic 152819863008 completed SUCCESS; geometry 152819864355 still in progress fetching pinned Mathlib cache. New geometry unverified. No further source edits or cancellation requested; no full degree matrix rerun.
