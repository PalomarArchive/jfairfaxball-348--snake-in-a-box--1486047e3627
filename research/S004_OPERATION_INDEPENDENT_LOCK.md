# S004 — Operation Independent Lock (2026-12-15)

**Outcome:** S003's paper proof of <=243 edges survives an independent session audit. S004 establishes **s(9)<=242 edges** by a new local-weight certificate, with exact finite arithmetic verified independently of its numerical discovery. This is a repository paper/computational proof, not an externally certified record or a Lean kernel proof. External published bounds are still 191–247, refreshed 2026-12-15 at https://leapsinbounds.org/constants/snake-in-the-box-9/. Starting main 2788ec68b202cfcb58883b81ac2095ef6d20cf3d, parent e0a48b569d21b319bc5f05b109cd5ae9bdbd76ec. Read all requested S001–S003 files, registers, instructions and S003 verifier. No SAT, global candidate search or owner laptop workload. No external submission.

## 1. Independent proof audit of S003

Conventions: Q9, induced path S with s vertices, m=s-1 edges, T complement; r(x)=deg_T(x), d=9-r, e(x)=number of adjacent endpoints, q(x)=number of squares with x their sole T corner, t(x)=number of all-T squares through x, F=number of all-T squares. a_j, Q_j, e_j sum the corresponding vertex count, q and e over degree j. Assume s>33; otherwise all bounds are immediate.

An induced path has two endpoints, internal degree 2, no cycles. Every chronological two-edge subpath determines one square with three S corners, and conversely. Thus sum q=s-2. Every endpoint has eight exterior neighbours, so sum e=16 even if marks overlap. The boundary is 9s-2(s-1)=7s+2; |T|=512-s and sum r=4606-16s. Count squares by S occupancy: total 4608, F3=s-2, F2-adj=8(s-1)-2(s-2)=6s-4. The incidence count 36s gives F2-opp=28s-4600+F. Counting pairs of S neighbours of a T vertex gives sum binom(9-r,2)=F3+2F2-opp=57s-9202+2F. Expanding, using count and degree sum, gives sum (r-2)(r-3)=3076-12s+4F. Also sum t=4F. The cap q<=max(0,d-1) holds because the graph on S neighbours of x formed by q two-step S bridges has a subdivision inside the path and is a forest (the middle vertex of each bridge is unique).

Component ownership: every nonempty component C of T touches S by cube connectivity. Starting from any owned S vertex v adjacent to x in C, follow the snake in either direction to w. The fourth corner z of the square x,v,w,z is either T (so w is owned by C), or S (then z is the next chronological vertex, owned via x). At an endpoint the latter case is impossible. Consequently both endpoints are owned and every snake edge has an owned endpoint. A singleton or a two-vertex component can own at most 9 or 16 S vertices, respectively, and a vertex cover of a path with m edges needs at least m/2 vertices. Thus s>33 excludes r=0 and adjacent exterior leaves.

For each exterior edge xy, among the eight other directions let h count opposite S edges and k count all-T squares. Inclusion-exclusion gives h=d(x)+d(y)-8+k. Counting incidences of S edges at S neighbours of x gives 2d-e=2q+sum h, and sum k=2t. Hence
  2q = 2(9-r)-e-r(10-r)+sum_{y~_T x} r(y)-2t.                 (1)
Modulo two this gives the S002 H identity deg_H(x)=e mod 2, where H consists of exterior edges joining opposite r-parities. At r=1, t=0 and neighbour degree at least 2, so 2q>=9-e; integrality gives q>=5-e (for e=2, stronger q>=4). This proves L.

Degree-two geometry. Translate x to 0; write its two T neighbours a,b (distinct coordinate unit vectors), c=a+b and I the other seven unit directions. If e=0, each i in I is internal S.
* q=0 trap: all i+j for i,j in I distinct are T. Therefore every i has both S neighbours a+i,b+i. The vertex c+i is T, since otherwise it closes the four-cycle i,a+i,c+i,b+i. The only possible further S neighbour of a+i or b+i is a+i+j or b+i+j, respectively. Each of these is adjacent to the corresponding two layer vertices and cannot have another S neighbour. The nonempty union of the 7 base vertices, 14 layer vertices and at most 7 further vertices (one extra incidence per layer vertex, two per further vertex) is closed under S adjacency. Connectivity forces s<=28, contradiction.
* q=1: there is exactly one pair i,j in I with i+j in S. For each of the other five directions k, both a+k and b+k are S and c+k is T by the four-cycle test. For i,j exactly one of a+i,b+i and exactly one of a+j,b+j is S; denote them u_i,u_j. If c is internal S, its only possible S neighbours are c+i,c+j, so both must be S. The eight distinct vertices i,i+j,j,u_j,c+j,c,c+i,u_i form an eight-cycle, contradiction. This explicitly resolves the eight-cycle concern (no assumption on which layer is chosen).
* If c is an endpoint, the path beginning at c necessarily goes c,c+k,u_k,k for k=i or j. Its second and third transition directions are the two directions a,b. Thus c uniquely owns x=c+a+b; there are at most two such x.
* If c is T, the square x,a,b,c is all T, r(c)>=7 (a,b and the five generic directions), and r(a)+r(b)=6 with degrees in {2,3,4}, because each exceptional direction gives exactly one further T neighbour among the two companions. In particular the pairs are (2,4) or (3,3). No other unmarked q=1 degree-two corner can own this same square: the opposite corner is high, and either adjacent corner would require the other companion to be high.

Thus unmarked r=2 have q>=1; the exceptional q=1 owners are bounded by F+2. Marked r=2 can be charged two deficit units per mark. Therefore Q2>=2a2-2e2-F-2. Combine with Q1>=5a1-e1 and e1+2e2<=32. First moments give 4a1+2a2=26s-6140+2 sum_{j>=4}(j-3)a_j. The square identity gives 4F=2a1+sum_{j>=4}(j-2)(j-3)a_j-3076+12s. Substituting in s-2>=5a1+2a2-34-F yields
  22s+a1/2+sum_{j>=4}(j-3)(10-j)a_j/4<=5403.
All coefficients nonnegative. For same cube-parity endpoints, marks lie in one cube parity, hence no adjacent marks. At r=2,e=1,q=0, (1) gives neighbour degree sum 3+2t, with t=0 or 1. If t=0 the neighbours have degrees 1,2; the leaf is marked by (1) modulo two, contradicting independence of marks. Thus t=1, and degrees 2,3 (a leaf cannot be on a square). These owners cannot collide with an unmarked q=1 square owner, by the companion/opposite degree facts above. Nor can two marked q=0 owners coincide on a square: they cannot be adjacent, and if opposite their degree-two companion y has two degree-two neighbours and t=1. Formula (1) gives 2q(y)=-e(y), hence e=q=0, contradicting the trap. The charge is now Q2>=2a2-e2-F-2, giving the same inequality with RHS 5387. At s=245, 22s=5390, contradiction. Every longer path contains a 245-vertex induced path. Hence <=243 edges. No flaw found in S003. Its proof is independently rederived here, not externally peer-reviewed.

## 2. New cross-endpoint matching bound (all endpoint parities)

Define three flags at each exterior vertex, all restricted to r=2:
 A: e=0,q=1,t=0 (endpoint owner).
 B: either e=0,q=1,t=1 or e=1,q=0,t=1 (square owner).
 C: e=1,q=0,t=0 (nonsquare marked zero).
Let A,B,C also denote total counts. By the preceding geometric proof, A<=2. Every B owns its unique all-T square. The marked zero B has companion degrees (2,3) by (1); the unmarked B has (2,4) or (3,3) and opposite degree >=7. The two classes cannot collide: if a marked zero were adjacent to an unmarked owner, its two neighbours on the square would have degrees 2 and >=7, impossible; it cannot be opposite a high vertex. Two marked zero owners cannot be opposite, even when their marks have different endpoint sources: their common degree-two companion would have two degree-two neighbours and t=1, so (1) forces e=q=0, contradicting the trap. Thus each multiply owned square has exactly two adjacent marked zero owners. Write D0 for the number of such squares, U for the number of all-T squares with no B owner. Then F=B-D0+U, U>=0.

Every C has neighbours of degrees 1 and 2 by (1). Its leaf has odd endpoint incidence since 2q(leaf)=9-e(leaf), so e(leaf)=1. The edge from each C to that leaf and the edge between the two owners of every doubly owned square form a matching of marked-to-marked exterior edges: C vertices are not B, every leaf has one neighbour, and each B has a unique square. Thus matching size C+D0. Same-parity endpoints imply size zero. For opposite-parity endpoints at distance D>=3, a cross edge from u+i to v+j forces D=3, i,j distinct members of the endpoint difference set (symmetric difference of coordinate sets has size one). At most three marked sites on each end can participate, hence C+D0<=3, or zero at distances 5,7,9. In fact at D=3 the bound is min(3-[first direction in difference set],3-[last direction in difference set]) since those directions are snake neighbours, not exterior marks. This is a precise first/last word-symbol refinement; no reliance on H trail lengths is needed. This immediately generalizes S003's Q2 bound to Q2>=2a2-e2-F-2-3 for opposite endpoint parity, since e=2 covers both deficit units and all exceptions charged to A,B,C. Alone this is not enough for 242.

## 3. Main theorem: local-weight dual gives <=242 edges

For all x in T define the integer potential
 P(x)=48-16r-2q-9e-6(r-2)(r-3)+8t+sum_{y~_T x} W(r,r(y))-14 A(x)-8 B(x)-10 C(x).
The antisymmetric W is specified by this upper triangle; each row lists W(r,k) for k=r+1,...,9. W(r,r)=0 and W(k,r)=-W(r,k).

| r | successive entries |
|---|---|
|1|-3,-10,-1,-8,1,-6,3,0|
|2|-7,-14,-15,-20,-13,-18,-11|
|3|-7,-14,-17,-22,-25,-30|
|4|-2,-8,-14,-20,-26|
|5|3,-1,-5,-9|
|6|4,0,-4|
|7|4,0|
|8|1|

**Local lemma: P(x)<=0.** Here is the complete exact arithmetic certificate. For r=1,2,3 consider every sorted multiset K of r integers in 1,...,9, every e=0,1,2, and every integer t in [0,binom(r-number of 1s in K,2)] (a leaf cannot lie on a square). Exclude K=(1) at r=1; compute 2q by (1), retaining only even integers in [0,2(8-r)], and discard r=2,e=0,q=0 by the trap. All actual vertices satisfy these conditions. Compute P with the displayed W. For auditability the maxima indexed by (r,e) with entries ordered t=0,1,... are:

|r|e=0|e=1|e=2|
|---|---|---|---|
|1|0|0|-12|
|2|0,0|0,0|-2,-8|
|3|0,0,0,-6|-12,-12,-16,-20|-26,-26,-32,-34|

These are only 744 small arithmetic profiles, not possible snakes; exact enumeration in verify_s004.py reproduces every maximum. The check is also a finite mathematical proof: substitute the explicitly bounded integer tuples in the displayed polynomial, using no floating point.

For r>=4 take lambda=6 if r=4, else 4. Add lambda times (1) rearranged to zero to P. The coefficients of q,e,t become -2-2lambda,-9-lambda,8-2lambda, all nonpositive. Let M_r=max_{1<=k<=9}(W(r,k)+lambda*k). Then
 P<=48-16r-6(r-2)(r-3)+lambda(2(9-r)-r(10-r))+r M_r.
For r=4,5,6,7,8,9 the pairs (M_r, upper bound) are (28,0),(27,-1),(32,0),(36,0),(37,-20),(42,-6). This proves the local lemma without enumerating any high-degree neighbourhoods.

Now sum over T. Antisymmetry cancels every edge exactly. Substitute the moments from §1:
  sum P = 278s-67716+8F-14A-8B-10C
        = 278s-67716+8U-14A-8D0-10C <=0.
Use U>=0, A<=2 and C+D0<=3:
  0>=sum P>=278s-67716-28-30 = 278s-67774.
At s=244 this is 58>0. In fact all s>=244 are excluded directly. Therefore s<=243 vertices, **s(9)<=242 edges**. With same-parity endpoints, or opposite-parity endpoint distance >=5, the stronger RHS constant is 67744, but s=243 still survives. No claim of <=241.

Discovery used a small linear relaxation of local degree multisets and a bounded integer optimization over dual weights (not snake enumeration/SAT). The final certificate consists solely of the displayed integer weights, proven ownership statements and exact arithmetic. Neither upstream C3 nor an external upper bound is needed for the implication. The 58 is a certificate margin, not a count of vertices or edges. The program verifies arithmetic and regressions, not Lean kernel formalization; no Lean executable was available.

## 4. High-degree geometry, transport, and exact surviving budget for 242 edges

For the next target s=243 (m=242), endpoints have same parity, so C=D0=0. Write R(x)=-P(x)>=0. Then exactly
  sum R(x)+8U = 162+14A <=190.
This is the residual resource, not a sufficiency claim. In particular a5+20a8+6a9<=190 (high-degree table), U<=23, and marked degree-three vertices cost at least 12 units each if e=1 or 26 if e=2. For r>=4 the stronger local inequality is
 R(x)>=-upper_bound_r+(2+2lambda)q+(9+lambda)e+(2lambda-8)t
          +sum_{y~_T x}(M_r-W(r,r(y))-lambda*r(y)).
The last summands are nonnegative. This exposes high-degree neighbours and unused squares as simultaneous resources. For the 243-edge target excluded above, no degree histogram or actual graph survives this relaxation. For 242 edges the remaining budget is not yet contradicted. A same-parity local-profile LP relaxation using the basic constraints did not certify 241; no exact feasible witness for that relaxation was preserved, so do not infer any actual snake.

Further owner-square geometry: at an unmarked B, two companions have degrees (2,4) or (3,3). If degree two, the companion y has exactly owner x and opposite c as neighbours; t(y)=1 and 2q(y)=r(c)-2-e(y). Thus an unmarked such companion requires even r(c)>=8 and q(y)>=3; a marked one is priced by e. In the balanced case, degree-three companion y has x,c and a third vertex z in one exceptional direction. The square through y,x,z cannot be all T (its fourth corner is the base S vertex in that direction), so 1<=t(y)<=2 and 2q(y)=r(c)+r(z)-7-e(y)-2t(y). For a degree-four companion, two of the six possible squares fail by the same argument, so t<=4. These are genuine extra 3-face incidence restrictions not used by the certificate. Upstream balanced_card_bound and unbalanced_companion_props already give related companion ownership and must be credited.

The S003 H syndrome remains exact: XOR of all H edge labels is the XOR of odd H vertices, equivalently first XOR last transition, since each endpoint has 8 marks and each coordinate other than its transition appears once. The S003 r3 neighbour excess identity follows from (1) by subtracting 3 per neighbour and summing: sum excess from high neighbours =2 L13+M23+e3+2Q3+2T3. Both identities hold and are potential further cuts; they are not needed to exclude 243. No claim of complement connectivity.

## 5. General odd-dimensional extension and word/fibre route

For odd n>=7, s>4(n-1)+1 suffices for absence of isolated vertices/adjacent leaves and the q=0 trap. The corner proof works with n-2 base directions and n-4 generic directions, giving opposite degree >=n-2>4. Marked-zero/cross matching proof is unchanged; L becomes Q1>=(n+1)a1/2-e1. Write N=2^n, K=n^2-9n+12. Square moment counting as above gives sum (r-2)(r-3)=K(N/2-s)+4+4F. Count and degree moments give 2a1+a2=(3-n)N+(2n-5)s+2+sum_{r>=4}(r-3)a_r. With mark budget M=2(n-1)+3 (opposite endpoint parity) or 2(n-1) (same parity or D>=5), eliminate F:
 (4n-11-K/4)s+(n-8)a1/2+sum_{r>=4}(r-3)(10-r)a_r/4
 <=[2(n-3)-K/8]N+M-5.
This is a general necessary inequality, not a useful universal closed bound without controlling negative degree coefficients for n>=11 (and the a1 coefficient for n=7). At n=9 it gives 5387 or 5390. It is not an extrapolation of the dimension-specific W table.

Actual Collatz original reports read at archive 23f58a9fdb6087a8103ebddd7f1e0662aac57887 in jfairfaxball-348/Collatz-Descent-Gap:
 RL122 path sessions/RL122/RL122_Owned_Run_Fibre_Physical_Strip_and_Packing_2026-08-26/RL122_OWNED_RUN_FIBRE_PHYSICAL_STRIP_AND_PACKING_2026-08-26.md, blob 405bef24c31c8102ed6df293bdbf3a7b7bd10c03.
 RL123 path sessions/RL123/RL123_Run_Fibre_Packing_Globalization_and_Low_L_Frontier_2026-08-27/RL123_RUN_FIBRE_PACKING_GLOBALIZATION_AND_LOW_L_FRONTIER_2026-08-27.md, blob e3d46d1db913e6d0924c9fda3ce57e61dbabd801.
The short commits are in the old archive, not current collatz history (fetch in current repo failed). RL122 requires primitive distinct physical states, ordinary unit increment, positive D and full Q=D x ownership; its dyadic and triadic spacing is not applicable to cube parity states. RL123 requires common actual run population and physical span, and its balanced unrestricted composition equality need not be primitive; the CRT product modulus and exact finite low-L residual are Collatz-specific. Original correction/demotion sections explicitly limit nontrivial-cycle scope, do not cancel generalized increment, do not infer physical ownership from a fake local word, and do not promote finite checks to global proofs. Checked modern RL reading index and searched two later correction ledgers and claim inventory for RL122/RL123; no literal matching demotion was found in those three files, not a complete later-ledger audit. No Collatz writes.

Transfer only the distinct-state/fibre-capacity mechanism. For a set J of k free coordinates, let A_f be the set of J-offsets of snake vertices in quotient fibre f, h_f=|A_f|, v_f the number of chronological visits, and p_f the number of endpoints therein. For adjacent quotient fibres f,g, exactly |A_f intersect A_g| snake edges cross between them (all possible cube edges are induced). Therefore
 sum_{g~f} max(0,h_f+h_g-2^k) <= sum_{g~f}|A_f intersect A_g| = 2v_f-p_f.
In particular two adjacent fibres each visited once cannot both have h>2^(k-1): overlap >=2 would require two cross edges between two distinct contiguous path intervals, impossible. This is a joint capacity inequality, not an assertion that projected visits are distinct physical states. For k=2, occurrences of two consecutive transitions with the same unordered pair of coordinates have start-index differences at least 4: gaps 1,2,3 give a forbidden repeated prefix or odd-weight-one factor (including reverse order). Their three-vertex subsets occupy >half of their square fibres, so their quotient fibres are distinct and independent (overlap of offsets would create a nonconsecutive cube edge). At most 2^(n-3) occurrences per pair. More general dense repeated windows require explicit chronological separation; unrestricted projected word repetitions are not injective. The general binary fibre syndrome from A(E+P)=S remains exact: h_f mod2 = k(e_f+p_f)+sum_{g~f}(e_g+p_g) mod2, e_f=|E intersect fibre f| mod2, E exterior even degree set, p_f endpoint count. The projected operator squares to I for odd n. This can combine with the new exact slack budget, but no contradiction or constructive 192-edge witness was obtained.

## 6. Provenance, verification and limitations

Published record: Leaps in Bounds lists K. Hashimoto, Complement-Shell Inequalities, Coupled Terwilliger Semidefinite Hierarchies, and Closed-Form Upper Bounds for Snakes and Coils in Hypercubes, Zenodo 2026-12-07, DOI https://doi.org/10.5281/zenodo.24916160, upper 248. DOI, record and API retry failed; full paper not accessible, so exact novelty against Hashimoto is unresolved. pinetail-a submitted upper 247 on 2026-12-10. Actual source inspected: daniel-munro/leaps-in-bounds formal/LeapsInBounds/Proofs/HypercubeF1Cuts.lean blob 304d8eb7b3a42ee58d38fdbe4250e03b2aab4aad (yn2_twoR_pos, yn2_r1_data, Ec_card_le_E0, yn2_r1_degrees, balanced_card_bound, unbalanced_companion_props, yn2_deficit_ge9, snake_c3_sharp); ShellLPBounds.lean blob b09a79f92d51dd3a9f390eb740b0b01087f32744, snake_9_upper. The latter actually combines shell count, degree moment, C3 and eightF5 with multipliers 40,4,4,1; it does not use this displayed local potential. S003 already identifies the square moment with eightF5_identity and the q=0/q=1 local geometry as overlapping upstream. S004 credits those ingredients, claims the new cross-endpoint matching and explicit antisymmetric degree-neighbourhood certificate as distinct relative to the inspected 247 proof, not established first discovery in all literature. No external submission or kernel execution.

Exact checker run in assistant environment (standard-library Python): 744 low-degree arithmetic profiles, six high-degree maxima, exact global margin 58; known 191-edge path (upstream transitions blob 3da7200fece0780a94fe16fc64ed65cf218c2930, construction attributed to Orland et al., witness published by daniel-munro) independently validated; 319 deterministic sampled Q9 paths/prefixes with s>33 checked (endpoint distances 2:23,3:58,4:78,5:81,6:54,7:20,8:4,9:1). All assertions passed, including S003 scalar inequalities, local balance, ownership collision conditions, matching and coordinate syndrome. Sample checks are not a substitute for the proof; no large snake search was run. No independent Lean environment; no complete prior-art or formal audit. Next session should red-team the finite certificate and attack 242 edges (243 vertices) via the exact 190-unit slack, parity-specific resources and companion/face incidence; consider a purely analytic simplification and formalization before any external submission. See NEXT.md.
