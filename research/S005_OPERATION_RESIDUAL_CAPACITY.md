# S005 — Operation Residual Capacity (2026-12-15)

Outcome: S004 <=242 edges independently arithmetic-checked and its geometric proof red-teamed without a flaw found. S005 gives a new exact local integer certificate for **s(9)<=241 edges**, pending independent geometric review and formalization. No external submission or Lean kernel proof. Starting main 841894055cc10d27ad45f371af366571f83d0abb. External record remains 191–247, refreshed at https://leapsinbounds.org/constants/snake-in-the-box-9/. Hashimoto DOI 10.5281/zenodo.24916160 inaccessible again. Upstream source blobs inspected: HypercubeF1Cuts.lean 304d8eb7b3a42ee58d38fdbe4250e03b2aab4aad, HypercubeShell.lean 5d0e966b073ec574212f22fa3f06ce63271a2815, ShellLPBounds.lean b09a79f92d51dd3a9f390eb740b0b01087f32744. Local q=0 trap and companion geometry overlap upstream; no complete priority claim.

## 1. S004 audit

Use S004 notation: S snake vertices, s=|S|, T complement, r exterior degree, e adjacent endpoints, q three-S squares with sole T corner x, t all-T squares at x, F all-T squares. A/B/C flags as defined there. The exact local identity is 2q=2(9-r)-e-r(10-r)+sum K-2t where K is the multiset of exterior neighbour degrees. The q cap follows by subdividing the graph on S neighbours into a subgraph of the snake (acyclic), giving q<=max(0,8-r). The t cap is binom(r-#degree1 neighbours,2). No isolated or adjacent leaves for s>33: a complement component owns a vertex cover of the snake by following square corners along the path. The unmarked r2,q0 trap has seven base S neighbours, fourteen forced S layer vertices, and at most seven further S vertices closing the component; hence s<=28. For q1 the five generic base directions force both layer vertices into S and the double-layer vertex into T. If the opposite corner is internal S it must join the two exceptional directions, making the eight-cycle in S004. If an endpoint, its second and third path transitions identify the owner uniquely. If T, its degree >=7 and companions have degrees (2,4) or (3,3).

Marked zero B has companions (2,3) by local identity; see stronger opposite-degree proof below. It cannot collide with an unmarked B because the high opposite would have to be a low companion or low owner. Two marked B opposite one another force their degree-two companion to have q=e=0 by local identity, impossible. Adjacent double owners and C-to-marked-leaf edges form a matching since each B has a unique square, each leaf degree1, and C and B disjoint. Such an edge between marked sites can only join distinct endpoint neighbourhoods, with endpoints at distance3; its sites use two distinct endpoint-difference directions. At most three such edges. Same parity makes them impossible. Hence F=B-D0+U, A<=2, C+D0<=3. The moment identities in S004 follow by boundary and square counts; summing P cancels antisymmetric neighbour weights and gives 278s-67716+8U-14A-8D0-10C. At s=244, lower bound 58>0. Independent JS enumeration (different loop implementation) verifies all 744 low profiles and high-degree bounds 0,-1,0,0,-20,-6. No new Lean proof.

## 2. Parity-specific balances for the 242-edge target

Assume s=243. Label the endpoint cube parity 0, the other 1. S counts (122,121), T counts (134,135). Every exterior edge joins the two classes. Total boundary is 7s+2; exterior degree sum 4606-16s=718, so each class has degree sum 359. All 16 endpoint incidences are in parity 1. Each q corresponds to the middle S vertex of a consecutive two-edge subpath; the missing square corner has the same parity as that middle vertex (both are adjacent to the same two S vertices). Thus q sums (120,121). All-T squares have two corners per parity, t sums equal. Total sum ((r-2)(r-3)-t)=3076-12s=160. For each r,k, number of parity-0 degree-r to parity-1 degree-k exterior edges is counted equally from both sides. At most two vertices have e=2: distinct cube vertices have common neighbours only at distance2, when exactly two. A<=2 and A only in parity0, since owner is diagonal from its endpoint. C=D0=0. Hence F=B+U. These balances do not require complement connectivity.

## 3. Companion and high-square capacities (the cuts actually used)

All B owners have one square and no two own the same square. Unmarked B opposite has r>=7, companions (2,4) or (3,3) as above. Marked B has r2,e1,q0,t1. Translate owner to 0 with exterior directions a,b, opposite c=a+b. Seven other base vertices are in S, exactly one endpoint. Since q=0, no pairwise base sum is in S; each of six internal base vertices i has both a+i and b+i in S. Then c+i is in T to avoid a 4-cycle. At the endpoint base direction exactly one of a+i,b+i is in S. Thus c is T with at least eight T neighbours (a,b and six internal directions), and companions have degrees (2,3). In particular every owned square has exactly one degree>=6 vertex, opposite the owner, never adjacent. This proof is independent of any high-degree potential.

Define n_j(x) counts of j in K. Define c2(x)=1 if r=2,t=1,n_2>0,max K>=6, else 0. Each owner having a degree-two companion contributes one incidence to a c2 vertex of opposite parity. Such a companion has only one square and therefore cannot be charged twice (owners inject into squares). For p=0,1,
 L2p = sum_{x parity p} B(x)*[n_2>0] - sum_{x parity 1-p} c2(x) <=0.

For parity-0 owners, all unmarked, each degree-three companion y is on the owned square, has neighbours owner, high opposite and one extra z in an exceptional base direction. The square using y's owner and z cannot be all T: its fourth corner is the base S vertex. Thus t(y)<=2. Every owner-companion charge corresponds to a distinct all-T square through y using one degree2 and one degree>=6 neighbour. Consequently c3(x)=min(t,n_2*sum_{k>=6} n_k) if r=3,t<=2, otherwise 0, bounds the charges at x. Hence
 L30 = sum_{x parity0} B(x)*n_3 - sum_{x parity1} c3(x) <=0.
No need for the corresponding marked-owner degree-three cut. Distinct squares, not just distinct neighbours, justify the capacity.

Let H0 = sum t(x) over parity0 vertices with r>=6. Each owned square has exactly one high corner of owner's parity. Unowned squares can have at most two parity0 high corners. Thus H0<=B0+2U. Since U=F-B and sum t=4F,
 Lh=H0-B0-(sum t)/2+2B<=0.
This is a parity-specific global incidence cut. Other discovery constraints (opposite capacity, degree-four companion and parity1 high-square cuts) had zero dual coefficients; they are not relied upon.

## 4. Exact integer certificate

See [verify_s005.js](verification/verify_s005.js) for the complete integer matrix (9x9 edge-balance multipliers E and 2x4 parity moments Y) and code. The score of each local profile is twice the following weighted linear combination (factor two removes the half in Lh):
- Y[p] dotted with (1,r,e,q);
- E[r,k] for each neighbour degree k if p=0, minus E[k,r] if p=1;
- -65257 times t*(1-2p);
- -213542 times ((r-2)(r-3)-t);
- -223398 times [e=2], -634846 times A;
- -42398 times the local contribution to L20;
- -22566 times local contribution to L30;
- -102434 times local contribution to L21;
- -102434 times local contribution to Lh.

The per-profile score is <=0 for all admissible (p,r,e,q,t,K). Enumerate sorted multiset K in {1,...,9} of size r, e in 0..2, t from 0 to binom(r-n1,2); retain integral q in the cap by local identity; remove adjacent leaves, unmarked r2 q0, C, B with impossible companions, parity0 marked sites and parity1 A. This is a relaxation: every actual exterior vertex is included, not every retained profile is realizable. **No S004 slack cutoff is used in the final check.** Python discovery used q loops and NumPy exact integer matrix verification; separate JavaScript verifier used t loops, integer safe-range assertions and a direct local score. Both return 122714 profiles, degree-wise maximum doubled scores (0,0,-2,-4,-10,-2,0,-6,-10). No snake search, SAT or user laptop workload. All non-equality multipliers are nonpositive. Sum the undoubled score over T. Equalities cancel E and t-parity and fix the other moments. Since count(e=2)<=2 and A<=2, and the other four L cuts <=0, the sum is >=
 999989*134-213531*359+29370*120
 +1000000*135-453136*359+20622*16+22714*121
 -213542*160-223398*2-634846*2
 =384611>0.
But each local score is <=0, contradiction. Hence no 243-vertex induced path. Every longer snake contains a 243-vertex prefix, so **s(9)<=241 edges**. The integer margin is in arbitrary dual units, not vertices. Numerical discovery used a bounded local LP and iterative column separation, not global graph enumeration; the final proof only needs the integer table and geometric lemmas. First dense solve timed out; second separation solve succeeded. Initial independent JS transcription subtracted companion capacities on both parities rather than only the opposite parity; detected by assertion, corrected, full pass. No inference from failed transcription.

## 5. Next frontier and limitations

At s=242 vertices (241 edges), endpoint parities are opposite, S counts 121 each and T 135 each. Sum r per parity=367, q sums=120 each, e sums=8 each, no e=2. Moment sum ((r-2)(r-3)-t)=172. S004 gives sum R+8U=440+14A+8D0+10C<=498 (A<=2, C+D0<=3). The new marked B opposite-degree lemma actually eliminates D0 globally: every B owner has precisely one high opposite corner (r>=7 unmarked, r>=8 marked), and both companions have degrees <=4. Any adjacent second owner would have a low opposite; any opposite owner would have high degree, not 2. Thus D0=0 for all endpoint parities and F=B+U globally. C can occur only at endpoint distance3; at D>=5 C=0. Separate D=3 with first/last transition restrictions. The same unique-owner geometry gives high-square capacities for both parities; the degree-three companion cut for marked owners should be independently audited. This simplifies the opposite-parity frontier to sum R+8U=440+14A+10C<=498. This is a new exact frontier, not an exclusion of 241 edges. The D0 elimination is a consequence of the marked B geometry, not a separate numerical certificate.

No completed Lean formalization, general-dimension improvement, fibre contradiction or 192-edge construction in this session; prioritize these as follow-ups. S004 RL122/RL123 transfer remains a possible independent route, not used here. No external acceptance or novelty beyond inspected sources established. The full Hashimoto preprint is still inaccessible. User should not report an externally certified bound until independent verification and submission.
