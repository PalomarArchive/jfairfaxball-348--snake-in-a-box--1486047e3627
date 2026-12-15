# S006 — Operation Opposite Parity (2026-12-15)

Starting main decc0e9be131567ea10c5846ea9868cdbb2b8234. S005 <=241 edges survives independent arithmetic and geometric audit. **No <=240 proof in S006.** Two explicit symmetric integer local-profile aggregate models survive the strengthened relaxation (not actual snakes). External record still 191–247 at https://leapsinbounds.org/constants/snake-in-the-box-9/; Hashimoto DOI 10.5281/zenodo.24916160 again inaccessible. No external submission, no Lean executable/kernel run, no full priority claim. Read requested sources/registers (S003/S004/S005, scripts and current instructions). No SAT or snake enumeration.

## 1. Audit and compression of S005

At s=243 endpoints same parity 0, T sizes 134,135, degree sums 359 each, marks 0,16, q sums 120,121 (middle S vertices at indices 1..241). Two endpoints share at most two cube neighbours (only at distance 2), so count(e=2)<=2. A owner is opposite its uniquely identified endpoint on a square, hence parity0 and A<=2. C requires adjacent marked sites, impossible in same parity. The local identity, forest q cap, leaf square cap, q=0 unmarked trap and A ownership arguments of S003/S004 withstand review.

Marked B at x=0 has exterior directions a,b and q=0, e=1, t=1. Of seven S base vertices i, six internal vertices force a+i,b+i into S; c+i (c=a+b) cannot be S by the induced 4-cycle. Hence r(c)>=8 (six directions plus a,b), and at the single endpoint direction exactly one layer neighbour is S. Companion degrees are 2,3. For unmarked B, q=1, the five generic directions give r(c)>=7 and companion degrees (2,4) or (3,3). Every owned square has exactly one high corner (>=7), opposite its owner, so duplicate ownership D0=0 for all endpoint parities. A second adjacent owner would have a low opposite, and an opposite owner would be high, contradiction. Degree-two companion capacity injects into unique squares; degree-three companion has one extra T neighbour z in an exceptional base direction, and the owner-z square is not all T because its fourth corner is the S base vertex. Therefore t<=2. This applies also to marked B's degree-three companion: its extra T neighbour is in the endpoint base direction, and is itself a marked site of the same endpoint. Degree-four companion similarly loses two possible squares, t<=4. Each owner charge is a distinct square and uses one degree2 and one high (>=7, >=8 for marked B) neighbour at the companion. S005 c2,c3 using >=6 are valid weakenings. High-square cut H_p<=B_p+2U is valid: exactly one high per owned square, in owner's parity; an unowned square has at most two high corners per parity. Also H_p>=B_p.

Independent q-first verifier reproduces all 122714 scores, maxima (0,0,-2,-4,-10,-2,0,-6,-10), margin 384611. All inequality multipliers in S005 nonpositive, equalities cancel, so positive global lower bound contradicts nonpositive local scores. No flaw found. Prefix argument gives <=241 edges. This is independently audited paper/computational proof, not external certification.

Compressed arithmetic: for r>=4 all flags and companion terms vanish. For fixed p,r, define D_j(a,b) as maximum doubled signed E-neighbour sum over j neighbours, with a degree-one neighbours and degree sum b. D_0(0,0)=0, other entries absent. Recurrence D_{j+1}(a+[k=1],b+k)=max of D_j(a,b)+2 E[r,k] (p0) or -2 E[k,r] (p1), over k=1..9. Enumerate admissible e,q and compute t=(2(9-r)-e-r(10-r)+b-2q)/2, with 0<=t<=binom(r-a,2). Everything else in score depends only on p,r,e,q,t. DP exact maxima (r4..9): p0 -24,-22,-2,0,-6,-10; p1 -4,-10,-12,-22,-24,-40. 2369 feasible high state/e/q combinations and 1000 low profiles = 3369 checks after max recurrence. Independent full enumeration and DP both executed; see verify_s006.js. This is smaller, not a Lean proof.

## 2. Opposite parity: new geometry and exact residual

At s=242, both snake parities have 121 vertices, T counts 135 each; degree sums 367, q sums 120, endpoint incidences 8. No e=2. Put M_p=sum_p((r-2)(r-3)-t), T_p=sum_p t=2F, W_p=sum_p sum neighbours W(r,k); M0+M1=172, W0+W1=0. A_p<=1. Each A is diagonal to its identified endpoint and its two exterior neighbours are marked by that same endpoint. A-to-marked-site charges inject into marked sites because at most one A per endpoint and e<=1. For each degree k, sum_p A*n_k <= sum_other [r=k,e=1,n_2>0]. This is a new endpoint-site cut.

C=(r,e,q,t)=(2,1,0,0) has a degree-one neighbour y, marked by the other endpoint. D=3 necessary. Write endpoints u,v=u+Dvec (three directions), C=x=u+i, y=v+j with i,j distinct in Dvec. The leaf y has another cube neighbour u+k in the neighbourhood of u, with k the remaining direction of Dvec. Since y has only one exterior neighbour x, u+k is S and must be u's first snake neighbour. Thus any C forces at least one first/last direction in Dvec, removing one of the three sites from cross-mark matching. Therefore **C<=2**, versus previous 3. If D>=5 C=0. More explicitly, the other cross neighbour of x is v+k; if exterior, it is x's remaining degree-two neighbour. Also v's first direction cannot i, because v+i is adjacent to u+k and would be a chord of the long snake. These directional restrictions can be tracked in future refinements.

H (opposite-r-parity T edges) has 16 odd vertices. Decompose into eight trails connecting paired odd sites plus cycles; for D>=5 each pair distance>=2 so |H|>=16. At D=3 at most three pairs can be adjacent (cross-site matching); others cost >=2, giving >=13. But |H| is even since sum H degrees in each cube parity is 8 mod2. Therefore |H|>=14 at D=3.

Using S004 P and R=-P>=0, D0=0 gives sum R+8U=440+14A+10C<=488 (<=468 at D>=5). Parity-specific identity:
 R_p+4U=6M_p-296+4(B_p-B_other)+14A_p+10C_p-W_p.
Here 296=48*135-16*367-2*120-9*8. This follows by writing sum_p P=296-6M_p+4F-14A_p-8B_p-10C_p+W_p. Exact, no assumption of symmetry.

## 3. Exact barriers, both distances

Construct local profile columns (r,K,e,q,t) from the local identity; exclude unmarked r2 q0, adjacent leaves, impossible B companion pairs. For each parity enforce count, degree, mark, q and square moment, degree-pair edge handshake, t parity, A and C limits, H parity/lower bound, companion capacities (degree2/3 all and marked B separately, degree4), opposite high capacities by companion pair type (2,4), (3,3), (2,3) with thresholds 7,7,8 and min(t, number of candidate neighbour pairs), plus combined opposite capacity. Enforce unique square ownership, both high incidence bounds, A-site degree-wise capacities and C-leaf injection. r3 excess identity is implied by local balance and degree-pair handshake; checked implicitly. This is a local aggregate relaxation, not global realization.

Numerical discovery: pooled rational LP on 26203 restricted local columns (r<=7) found feasible rational models for both cases; then integer local profile optimization on 855 restricted columns, symmetric parity classes, found integer models. The restrictions were used solely to find witnesses, never to exclude actual profiles. The discovery high-incidence row 2H_p+2B_p<=T_p in the symmetric search was unnecessarily restrictive and is not a general necessary inequality; it was corrected in the exact verification to B_p<=H_p<=B_p+2U. Both witnesses satisfy the actual cuts. No numerical infeasibility or unsupported inference used. Exact integer verification, independent of solver, in verify_s006.js:
[
  {
    "case": "D>=5",
    "F": 36,
    "U": 2,
    "A": 2,
    "B": 34,
    "C": 0,
    "H": 160,
    "R": 452,
    "highPerParity": 18,
    "histPerParity": [
      12,
      42,
      73,
      1,
      0,
      1,
      6,
      0,
      0
    ],
    "cuts": [
      0,
      0,
      0,
      0,
      0,
      0,
      -1,
      0,
      -1,
      -1,
      -1,
      -3,
      -1,
      0,
      0,
      0,
      0,
      0,
      0
    ]
  },
  {
    "case": "D=3",
    "F": 20,
    "U": 0,
    "A": 0,
    "B": 20,
    "C": 2,
    "H": 104,
    "R": 460,
    "highPerParity": 10,
    "histPerParity": [
      16,
      26,
      87,
      1,
      0,
      1,
      4,
      0,
      0
    ],
    "cuts": [
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      -1,
      -2,
      -3,
      0,
      0,
      0,
      0,
      0,
      0,
      0
    ]
  }
]

Both parity classes have identical profile multiset, so all full parity-specific edge-type equalities follow from symmetric edge count matrix. Both models have integer F, even |H|, all moment and residual equalities. For D>=5 F=36, B=34, U=2, A=2, C=0, R=452. For D=3 F=20, B=20, U=0, A=0, C=2, R=460. These are explicit barriers to this relaxation, **not snakes and not sufficient conditions**. They do not specify individual marked-site arrangement or a cube embedding. In particular a coordinate H-syndrome and global 3-face compatibility have not been realized by these models. No exact excluding dual can exist for this particular system since the models satisfy it.

## 4. Second route and next priorities

The projected E-fibre syndrome from S003/S004 implies even E count in each cube parity (121 S vertices and one endpoint of opposite parity); this is already automatic from odd count 135 and odd degree sum 367. The models satisfy this necessary parity consequence; it alone is redundant. Coordinate-by-coordinate projected constraints plus RL122/RL123 joint occupancy capacity require actual fibre assignments, which the profiles lack. No successful fibre contradiction or 192-edge construction. A more promising independent local route is to match all-T square incidences across each exterior edge: current degree-pair edge handshakes do not specify which neighbour pairs form squares or whether their degree types agree across both ends. In particular zero-slack r3 vertices with K=(3,3,3), q=e=t=0 occur in both models; 3-face restrictions could rule out their packing near owner squares. S007 should attack that missing joint consistency and explicit endpoint direction cases. No Lean code or kernel execution, complete Hashimoto audit or new lower witness. No external submission.
