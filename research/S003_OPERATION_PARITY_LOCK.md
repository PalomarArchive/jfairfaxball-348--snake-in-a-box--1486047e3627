# S003 — Operation Parity Lock (2026-12-15)

Status: **paper derivation of s(9)<=243, pending independent audit and Lean formalization; no externally accepted record claim.** No candidate-snake search or SAT. Starting main e0a48b569d21b319bc5f05b109cd5ae9bdbd76ec (S002 checkpoint ff265ba3ac595f1d51dd58ca4640e93cacb62c1c). Read AGENTS, README, NEXT, S001, S002 and its verifier. External record checked: 191<=s(9)<=247 (edges), https://leapsinbounds.org/constants/snake-in-the-box-9/. The proof below is self-contained, and does not require the upstream LP inequality. Its local geometry overlaps the upstream Lean proof and must be credited.

## 1. Audit of the actual upper-247 proof

Retrieved actual source from daniel-munro/leaps-in-bounds:
- formal/LeapsInBounds/Proofs/ShellLPBounds.lean, blob b09a79f92d51dd3a9f390eb740b0b01087f32744, theorem snake_9_upper;
- formal/LeapsInBounds/Proofs/HypercubeShell.lean, blob 5d0e966b073ec574212f22fa3f06ce63271a2815, eightF5_identity;
- formal/LeapsInBounds/Proofs/HypercubeF1Cuts.lean, blob 304d8eb7b3a42ee58d38fdbe4250e03b2aab4aad, snake_c3_sharp, yn1_deficit_bound, yn2_deficit_ge9, yn2_twoR_pos, yn2_r1_data, Ec_card_le_E0, yn2_r1_degrees, unbalanced_companion_props.
Certificate submitted by pinetail-a 2026-12-10: https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/snake-in-the-box/snake-in-the-box-9-upper-247.yml. Source inspected, not independently kernel-compiled. Hashimoto's Dec 7 preprint DOI https://doi.org/10.5281/zenodo.24916160 (reported upper 248) and Zenodo record/API failed to load; full novelty audit incomplete.

Notation: s=|S| (vertices), m=s-1 edges, T=Q9\S, a_j=# exterior vertices of degree r=j, d=9-r, q(x)=# three-S squares with missing corner x, epsilon(x)=# adjacent endpoints, t(x)=# all-T squares through x, F=F0=# all-T squares (called F5 upstream), Q_j=sum q over r=j, e_j=sum epsilon over r=j. Assume s>33 throughout the main proof; smaller snakes cannot threaten these bounds. Sum q=s-2, sum epsilon=16. Uppercase S denotes the path vertex set; all induced degrees are in the indicated induced subgraph.

The actual Lean dual uses the shell count, first moment, C3: 10a1+4a2-a3<=2s+96, and F>=0, with a0=0. Multipliers are 40,4,4,1 on the two equalities, C3 and 8F. Define sigma=2s+96-10a1-4a2+a3>=0. Exact elimination gives
  sigma + 2F + 5a4+8a5+10a6+11a7+11a8+10a9 = 14420-58s.
At s=248 the budget is 36, hence F<=18 and at most 7 vertices have r>=4. The S002 example (a1,a2,a3,a4)=(25,129,85,25) has C3 left 681>592 and does not survive the actual external inequalities; S002 never claimed otherwise. The crucial insight is that the upstream proof of C3 uses q=0 and q=1 corner geometry but its final scalar dual no longer tracks the empty-square ownership of those corners. S003 exploits this loss, rather than claiming the local corner facts themselves as new. The square identity in S002 is already equivalent to eightF5_identity.

## 2. First moments and exact dispersion (self-contained)

Boundary degree sum = 7s+2, since S has s-1 edges. Thus |T|=512-s and sum_T r=9(512-s)-(7s+2)=4606-16s. Count square types F (0 S), F1 (1 S), F2a (adjacent 2 S), F2o (opposite 2 S), F3 (3 S), F4=0. F3=s-2 by unique chronological missing corner; F2a=8(s-1)-2(s-2)=6s-4. There are 36*128=4608 squares and 36s vertex-square incidences. Eliminating F1 yields F2o=28s-4600+F. Count pairs of S neighbours at an exterior vertex: sum binom(d,2)=F3+2F2o=57s-9202+2F. Expansion gives
  sum_T (r-2)(r-3)=3076-12s+4F.
No independence claim: this is exactly the upstream square identity in another basis.

## 3. Component and leaf lemmas

For each exterior component C, its S-neighbour set B covers every snake edge and contains both endpoints (S002). Proof: if v in B with neighbour x in C and w a snake neighbour, complete the square to z. Either z is in C and w in B, or z in S and w has both v,z as S neighbours, with z in B. In the second case z is the next chronological vertex; w cannot be an endpoint. Propagate in both directions from any owned vertex. Thus B is a vertex cover. A singleton C has at most 9 boundary incidences, and an isolated two-vertex edge at most 16; either would imply m<=2|B|<=32. Since s>33 neither occurs. Consequently a0=0 and an exterior leaf's neighbour has r>=2.

For completeness, S002 local balance: for xy in T, count squares with an opposite S edge h(x,y) and all-T squares k(x,y) through xy. Inclusion-exclusion on the other 8 directions gives h=d(x)+d(y)-8+k. Counting S-edge incidences at N_S(x) gives 2d-epsilon=2q+sum h; sum k=2t. Therefore
  2q(x)=2(9-r(x))-epsilon(x)-r(x)(10-r(x))+sum_{y~_T x}r(y)-2t(x).
For a leaf x (r=1), t=0 and 2q=7-epsilon+r(y)>=9-epsilon. Since q is integral and epsilon in {0,1,2}, q>=5-epsilon (indeed epsilon=2 gives q>=4). Summing:
  Q1 >= 5a1-e1.                                             (L)
No restriction on endpoint distance or parity is required for L.

## 4. The degree-two corner injection

Let x in T have r=2. Translate x to 0, let a=e_p,b=e_q be its two T neighbours, c=a+b, and I be the remaining 7 coordinate directions. Every e_i (i in I) lies in S. Assume epsilon(x)=0, so these seven vertices are internal to the induced path.

4a. q(x) cannot be zero. If zero, every e_i has exactly the two S neighbours a+e_i,b+e_i, since all e_i+e_j (i,j in I) are T. No c+e_i can be S: it would close a 4-cycle through e_i,a+e_i,b+e_i. Each a+e_i or b+e_i has at most one further S neighbour, necessarily in its own layer, of the form a+e_i+e_j or b+e_i+e_j. Each such further vertex has two S neighbours in that layer, hence cannot lead outside. The union of these three layers and the further vertices is closed under S adjacency; it is nonempty, so connectedness gives s<=3*7+7=28, contradiction. This recovers upstream yn2_twoR_pos.

4b. If q(x)=1, there is a unique unordered pair {i,j} of I with e_i+e_j in S. For k outside {i,j}, both a+e_k,b+e_k are S and c+e_k is T (4-cycle exclusion). For k=i,j, exactly one of a+e_k,b+e_k is S, because e_k is internal with one neighbour e_i+e_j. If c is internal S, both c+e_i and c+e_j must be S (a,b and all other c+e_k are T). Then the eight distinct vertices
  e_i, e_i+e_j, e_j, selected(a+e_j,b+e_j), c+e_j, c, c+e_i, selected(a+e_i,b+e_i)
form a cycle, impossible in S. Thus c lies in T or is an endpoint. This recovers upstream yn2_r1_data.

4c. If c is an endpoint, x is uniquely determined by that endpoint. Indeed its unique S neighbour is c+e_k for k in {i,j}. That neighbour's next S neighbour is the selected a+e_k or b+e_k, and the next after that is e_k, since these vertices already have the indicated two S neighbours. The second and third transition directions from c are therefore p,q in some order. Thus x=c+e_p+e_q is uniquely fixed by the first three transitions from c. At most two x have this ownership. This recovers upstream Ec_card_le_E0.

4d. If c in T, the square x,a,b,c is entirely exterior. The above analysis gives r(c)>=7 (all five c+e_k for k outside i,j, and a,b) and r(a),r(b)<=4 (x,c and at most two further T neighbours each). It follows that this square can have at most one unmarked degree-two q=1 corner: c cannot be one; for a or b to be such a corner its opposite b or a would need degree >=7, impossible. This is the joint square ownership step. Consequently the number of unmarked degree-two vertices with q=1 is <=F+2. The upstream r1_degrees lemma proves the degree constraints, but the 247 dual does not use this injection bound.

For marked r=2 vertices we can simply use q>=0 and charge at most 2 per endpoint incidence. Therefore
  Q2 >= 2a2 - 2e2 - F - 2.                                 (D)
Proof: start with two per degree-two vertex, subtract two per marked vertex (<=2e2), and one per unmarked q=1 (<=F+2). All unmarked vertices have q>=1.

## 5. First global certificate: <=244 edges

Combine L,D and Q>=Q1+Q2, with e1+2e2<=32:
  s-2 >= 5a1+2a2-32-F-2.
First moments yield 4a1+2a2=26s-6140+2 sum_{j>=4}(j-3)a_j.
Dispersion gives F=(2a1+sum_{j>=4}(j-2)(j-3)a_j-3076+12s)/4.
Substitution:
  s-2 >= 23s-5405 + a1/2 + sum_{j=4}^9 (j-3)(10-j)a_j/4.
All the degree coefficients are nonnegative. Thus 22s<=5403, s<=245 and m<=244. This needs no external bound or C3, only the self-contained lemmas. At s=248, even the weaker L replaced by Q1>=4a1 gives F>=28, whereas the actual Lean dual gives F<=18. This was the first S003 contradiction.

## 6. Endpoint parity lock: <=243 edges

Assume m even, equivalently s odd. Both endpoints have the same hypercube parity, so every marked exterior vertex (epsilon>0) has the opposite parity; in particular no two marked exterior vertices are adjacent.

For T edge graph H retaining opposite-degree-parity edges, S002 balance modulo 2 implies deg_H(x)=epsilon(x) mod 2: sum neighbouring r plus r equals epsilon, and deg_H has the same parity. This holds at all m, including common endpoint neighbours (epsilon=2).

Consider degree-two x with epsilon=1 and q=0. Its two exterior neighbours have opposite degree parity by the H equation. Neither is marked, because marks lie in one cube parity class. The odd neighbour cannot be a leaf: a leaf adjacent to degree-two x has H degree 1, so must be marked. Hence the odd neighbour has r>=3 and the even neighbour has r>=2. At r(x)=2 local balance reads 2q=sum neighbour r-2-epsilon-2t. Since t<=1, q=0 forces t=1 and neighbour degrees exactly 2 and 3. This x owns its unique all-T square.

This new ownership does not collide with any of the 4d unmarked degree-two q=1 owners: if the other owner is opposite x, then x would have r>=7; if adjacent to x, its opposite has degree 2 or 3 rather than >=7. Nor can two singly marked q=0 degree-two owners share an all-T square. They cannot be adjacent (same cube parity), so would be opposite. The degree-two neighbour y of one would then be adjacent to both; y is unmarked and its only neighbours would both have degree 2. Local balance at y, with t(y)=1, gives q(y)=0, contradicting 4a. Thus every all-T square is charged at most once across both owner types.

For marked r=2 with epsilon=1 use q>=1 except for this new owner type, which gets one extra unit of deficit; for epsilon=2 use q>=0 (two units already covered by epsilon). For unmarked vertices use the previous count. Combined ownership of both exceptional types <=F+2. Hence
  Q2 >= 2a2-e2-F-2.                                         (D-even)
Combining with L and e1+e2<=16, then the same elimination:
  s-2 >= 23s-5389 + a1/2 + sum_{j=4}^9 (j-3)(10-j)a_j/4,
  22s + a1/2 + sum_{j=4}^9 (j-3)(10-j)a_j/4 <= 5387.
At s=245, 22s=5390>5387, contradiction (margin 3 before degree penalties). No 244-edge induced path exists. Any longer snake contains a 244-edge induced subpath; therefore **s(9)<=243**. This is the strongest paper claim of S003; pending independent review. It excludes all s>=245, not merely the odd vertex counts. Neither external LP nor exhaustive enumeration is used.

## 7. Supplementary parity transport, algebra and word route

For m odd, endpoints at distance D in {3,5,7,9} (D=1 forbidden for m>=3). H has 16 odd vertices; by S002 |E(H)|>=13 for D=3, >=16 otherwise, with component cross-trail cost at least D-2. New exact coordinate syndrome: XOR all coordinate unit vectors labeling H edges equals XOR of odd H vertices (sum degrees mod 2). Each endpoint contributes XOR of its 8 exterior neighbours = XOR of all 9 unit vectors except its incident snake transition direction, since 8 copies of its position cancel. Consequently XOR labels of H equals first transition XOR last transition (also valid for even m counting marks with multiplicity). Thus H has odd coordinate usage precisely in the two endpoint directions if they differ, otherwise every coordinate count is even. This is an exact relation to the transition word, not a stronger universal edge lower bound.

Degree-three local resource: write L13=# r1-r3 edges, M23=# r2-r3 edges, T3=sum t over r3, and e3,Q3 similarly. Sum local balance at r3 after subtracting 3 per neighbour:
  sum_{xy in E(T), r(x)=3, r(y)>=4}(r(y)-3)
     =2 L13+M23+e3+2Q3+2T3.
So every r2-r3 transport edge costs one high-neighbour excess unit, and every r1-r3 edge two. Unmarked leaves attach to odd r>=3; marked leaves attach to even r when epsilon odd. This identity couples parity transport to high-degree capacity; it does not on its own eliminate the residual 243-edge target. At most 8 components by S002 endpoint ownership; connectivity is unproved.

GF(2) projection: for any coordinate subset J, let pi_J sum f over fibres mod 2. Then pi_J A=((9-|J|)I+sum_{i in J}flip_i)pi_J, so S002 inverse yields pi_J S=A_J(pi_J E+pi_J P). In particular one-coordinate projection swaps the two slice parities, and at 248 snake vertices (124 per parity) E has odd cardinality in each cube parity class by summing A(E+P)=S on that class. These are exact syndromes, not sufficient for connectedness. The original RL index was refreshed: RL122 de21a8f, RL123 6f4b64f (run-fibre packing) and RL20 (local/global counterword). Full original hypotheses/correction audit not completed; no RL lemma claimed transplanted or Collatz files modified.

## 8. Verification, barriers and handover

verify_s003.py run locally in assistant environment: exhaustive rooted paths Q1-Q4 counts 1,4,21,304; 200 deterministic random maximal paths in each Q5-Q9 (1000 total); largest sampled vertex counts 14,24,40,72,119 respectively, and all 200 Q9 samples exceeded 33 vertices. All assertions passed, including corner ownership, same-parity injection, dispersion, and coordinate syndrome. These are regressions not a general proof or a search for record snakes. The general proof is given above, and has not been independently audited or compiled in Lean. Full Hashimoto preprint and broader novelty check unavailable. No lower-bound construction; no complete component connectivity theorem. Prioritize independent verification of the claimed 243 bound before public submission, then attack 243 edges (244 vertices) by recovering endpoint parity savings and high-degree square incidence. NEXT.md contains full S004 prompt.
