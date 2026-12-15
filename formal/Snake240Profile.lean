module

public import Snake240Moment
public import Snake240Sum
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases

public section
namespace Snake240
open LeapsInBounds.SnakeInTheBox
open LeapsInBounds.Proofs.HypercubeShell
open Finset

/-- All five actual prefix moments, with the integer types required by sum_dual. -/
theorem pooled_all_moments (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    G.Y.card = 270 ∧
      (∑ x ∈ G.Y, (G.yDeg x : Int)) = 734 ∧
      (∑ x ∈ G.Y, (G.eps1 x : Int)) = 16 ∧
      (∑ x ∈ G.Y, (G.rCount x : Int)) = 240 ∧
      (∑ x ∈ G.Y, (((G.yDeg x : Int)-2)*((G.yDeg x : Int)-3) -
        (squareCount G x : Int))) = 172 := by
  let G := CubeSubgraph.ofSnake hp (by decide)
  obtain ⟨hy, hr, he, hq⟩ := pooled_first_moments p hp.1 hp.2
  change G.Y.card = 270 at hy
  change (∑ x ∈ G.Y, G.yDeg x) = 734 at hr
  change (∑ x ∈ G.Y, G.eps1 x) = 16 at he
  change (∑ x ∈ G.Y, G.rCount x) = 240 at hq
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hsnake : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp (by decide)
  have hs := G.shell_deg1 (by decide : 2 ≤ 9)
  rw [← G.sum_f_over_Y (fun m => m), hcard, hsnake] at hs
  change (∑ x ∈ G.Y, G.sDeg x) = 1696 at hs
  exact ⟨hy, by exact_mod_cast hr, by exact_mod_cast he,
    by exact_mod_cast hq, pooled_M G hcard hsnake hy hs⟩

/-- Actual complement adjacency, before taking neighbour degrees.
    Map, not Finset.image: repeated neighbour degrees must be retained. -/
@[expose] noncomputable def exteriorNbrs (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    Finset (Fin 9 → Bool) := by
  classical
  exact G.Y.filter (Adj x)

@[expose] noncomputable def rawProfile (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    List Nat := (exteriorNbrs G x).toList.map G.yDeg

@[expose] noncomputable def actualProfile (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    List Nat := (rawProfile G x).mergeSort (fun a b => decide (a ≤ b))

theorem profile_perm (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (actualProfile G x).Perm (rawProfile G x) := by
  unfold actualProfile
  exact List.mergeSort_perm _ _

theorem profile_length (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (actualProfile G x).length = G.yDeg x := by
  classical
  rw [(profile_perm G x).length_eq]
  simp [rawProfile, exteriorNbrs, G.yDeg_eq_adj]

theorem profile_mem (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    k ∈ actualProfile G x ↔ ∃ y ∈ exteriorNbrs G x, G.yDeg y = k := by
  rw [(profile_perm G x).mem_iff]
  simp [rawProfile]

theorem profile_multiplicity (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    count (actualProfile G x) k = count (rawProfile G x) k := by
  unfold count
  rw [((profile_perm G x).filter (· == k)).length_eq]

theorem sortedFrom_of_pairwise (K : List Nat) (low : Nat)
    (hs : K.Pairwise (· ≤ ·))
    (hb : ∀ k ∈ K, low ≤ k ∧ k ≤ 9) : SortedFrom low K := by
  induction K generalizing low with
  | nil => trivial
  | cons k K ih =>
    have hk := hb k (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    exact ⟨hk.1, hk.2, ih k htail (fun j hj =>
      ⟨hhead j hj, (hb j (by simp [hj])).2⟩)⟩

theorem profile_sorted (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool) :
    SortedFrom 1 (actualProfile G x) := by
  classical
  apply sortedFrom_of_pairwise
  · unfold actualProfile
    have h := List.pairwise_mergeSort
      (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        omega)
      (fun a b => by
        by_cases h : a ≤ b
        · simp [h]
        · have h' : b ≤ a := by omega
          simp [h'])
      (rawProfile G x)
    simpa only [decide_eq_true_eq] using h
  · intro k hk
    obtain ⟨y, hy, rfl⟩ := (profile_mem G x k).mp hk
    have hy' : y ∈ G.Y := (Finset.mem_filter.mp hy).1
    have hpos := complement_degree_pos G hcard hsnake y hy'
    have hdeg := G.sDeg_add_yDeg y
    exact ⟨hpos, by omega⟩

/-- A general mapped-sum bridge, retaining multiplicities. -/
theorem profile_map_sum (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (f : Nat → Int) :
    ((actualProfile G x).map f).sum = ∑ y ∈ exteriorNbrs G x, f (G.yDeg y) := by
  classical
  rw [((profile_perm G x).map f).sum_eq]
  unfold rawProfile
  rw [List.map_map]
  have h := List.sum_toFinset (fun y : Fin 9 → Bool => f (G.yDeg y))
    (Finset.nodup_toList (exteriorNbrs G x))
  simpa [Function.comp_def] using h.symm

theorem actual_edge_cancel (G : CubeSubgraph 9) :
    (∑ x ∈ G.Y, ((actualProfile G x).map (edge (G.yDeg x))).sum) = 0 := by
  classical
  calc
    _ = ∑ x ∈ G.Y, ∑ y ∈ G.Y,
        if Adj x y then edge (G.yDeg x) (G.yDeg y) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [profile_map_sum]
      unfold exteriorNbrs
      rw [Finset.sum_filter]
    _ = 0 := sum_edge_cancel G.Y Adj G.yDeg (fun _ _ => adj_symm)

/-- Other directions that complete a complement square on a given edge. -/
@[expose] noncomputable def squarePorts (G : CubeSubgraph 9)
    (x : Fin 9 → Bool) (i : Fin 9) : Finset (Fin 9) := by
  classical
  exact Finset.univ.filter fun j =>
    j ≠ i ∧
    LeapsInBounds.Proofs.HypercubeShell.flip x j ∈ G.Y ∧
    LeapsInBounds.Proofs.HypercubeShell.flip
      (LeapsInBounds.Proofs.HypercubeShell.flip x i) j ∈ G.Y

theorem squarePorts_flip (G : CubeSubgraph 9) (x : Fin 9 → Bool) (i : Fin 9) :
    squarePorts G (LeapsInBounds.Proofs.HypercubeShell.flip x i) i =
      squarePorts G x i := by
  classical
  ext j
  simp only [squarePorts, Finset.mem_filter, Finset.mem_univ, true_and, flip_self]
  exact and_congr_right (fun _ => and_comm)

#print axioms pooled_all_moments
#print axioms profile_perm
#print axioms profile_length
#print axioms profile_mem
#print axioms profile_multiplicity
#print axioms profile_sorted
#print axioms profile_map_sum
#print axioms actual_edge_cancel
#print axioms squarePorts_flip

/- S018: actual directional incidence, independent of owner/transport cuts. -/
local notation "F" => LeapsInBounds.Proofs.HypercubeShell.flip

theorem count_indicator (K : List Nat) (k : Nat) :
    count K k = (K.map (fun a => if a = k then (1 : Int) else 0)).sum := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    unfold count at ih ⊢
    by_cases h : a = k <;> simp [h, ← ih, Int.add_comm]

theorem profile_count_card (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    count (actualProfile G x) k =
      (((exteriorNbrs G x).filter (fun y => G.yDeg y = k)).card : Int) := by
  classical
  rw [count_indicator, profile_map_sum, ← Finset.sum_filter]
  simp

theorem profile_ks (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    ks (actualProfile G x) = ∑ y ∈ exteriorNbrs G x, (G.yDeg y : Int) := by
  unfold ks
  exact profile_map_sum G x Int.ofNat

@[expose] def exteriorDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => F x i ∈ G.Y)

theorem exteriorDirs_card (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (exteriorDirs G x).card = G.yDeg x := rfl

theorem profile_count_directional (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    count (actualProfile G x) k =
      (((exteriorDirs G x).filter (fun i => G.yDeg (F x i) = k)).card : Int) := by
  classical
  rw [profile_count_card]
  have hc : ((exteriorDirs G x).filter (fun i => G.yDeg (F x i) = k)).card =
      ((exteriorNbrs G x).filter (fun y => G.yDeg y = k)).card := by
    apply Finset.card_bij (fun i _ => F x i)
    · intro i hi
      simp only [exteriorDirs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [exteriorNbrs, Finset.mem_filter]
      exact ⟨⟨hi.1, adj_iff_exists_flip.mpr ⟨i, rfl⟩⟩, hi.2⟩
    · intro i _ j _ h
      exact flip_inj_coord h
    · intro y hy
      simp only [exteriorNbrs, Finset.mem_filter] at hy
      obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp hy.1.2
      refine ⟨i, ?_, rfl⟩
      simp only [exteriorDirs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.1.1, hy.2⟩
  rw [hc]

/-- The two endpoint direction sets, with the edge direction removed. -/
theorem squarePorts_inter (G : CubeSubgraph 9) (x : Fin 9 → Bool) (i : Fin 9) :
    squarePorts G x i =
      (exteriorDirs G x).erase i ∩ (exteriorDirs G (F x i)).erase i := by
  classical
  ext j
  simp [squarePorts, exteriorDirs, and_assoc, and_left_comm, and_comm]

/-- Overlap of two subsets of the eight lateral directions gives both
    elementary edge bounds. No path or profile assumptions are needed. -/
theorem squarePorts_overlap (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hy : F x i ∈ G.Y) :
    G.yDeg x + G.yDeg (F x i) ≤ 10 + (squarePorts G x i).card ∧
    (squarePorts G x i).card + 1 ≤ G.yDeg x ∧
    (squarePorts G x i).card + 1 ≤ G.yDeg (F x i) := by
  classical
  let A := (exteriorDirs G x).erase i
  let B := (exteriorDirs G (F x i)).erase i
  have hi : i ∈ exteriorDirs G x := by simpa [exteriorDirs] using hy
  have hj : i ∈ exteriorDirs G (F x i) := by simpa [exteriorDirs, flip_self] using hx
  have ha : A.card + 1 = G.yDeg x := by
    dsimp [A]
    rw [Finset.card_erase_of_mem hi, exteriorDirs_card]
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    rw [exteriorDirs_card] at hp
    omega
  have hb : B.card + 1 = G.yDeg (F x i) := by
    dsimp [B]
    rw [Finset.card_erase_of_mem hj, exteriorDirs_card]
    have hp := Finset.card_pos.mpr ⟨i, hj⟩
    rw [exteriorDirs_card] at hp
    omega
  have hu : (A ∪ B).card ≤ 8 := by
    have hs : A ∪ B ⊆ (Finset.univ : Finset (Fin 9)).erase i := by
      intro j h
      simp only [A, B, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at h ⊢
      exact h.elim And.left And.left
    have hh := Finset.card_le_card hs
    simpa using hh
  have hu' := Finset.card_union_add_card_inter A B
  have hla : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hlb : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  rw [squarePorts_inter]
  change G.yDeg x + G.yDeg (F x i) ≤ 10 + (A ∩ B).card ∧
    (A ∩ B).card + 1 ≤ G.yDeg x ∧ (A ∩ B).card + 1 ≤ G.yDeg (F x i)
  omega

/-- Every ordered empty pair is uniquely a first direction and a port. -/
theorem squarePorts_sum (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (∑ i ∈ exteriorDirs G x, (squarePorts G x i).card) = 2 * squareCount G x := by
  classical
  rw [two_mul_squareCount, ← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => (p.1, p.2))
  · intro p hp
    simp only [Finset.mem_sigma, exteriorDirs, squarePorts, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    simp only [emptyPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1.symm, hp.1, hp.2.2.1, hp.2.2.2⟩
  · intro a _ b _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases a
    cases b
    simp_all
  · intro p hp
    refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    simp only [emptyPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_sigma, exteriorDirs, squarePorts, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hp.2.1, hp.1.symm, hp.2.2.1, hp.2.2.2⟩

#print axioms count_indicator
#print axioms profile_count_card
#print axioms profile_ks
#print axioms profile_count_directional
#print axioms squarePorts_inter
#print axioms squarePorts_overlap
#print axioms squarePorts_sum


/- S019: finite incidence sums on the actual complement. -/
@[expose] def snakeDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => F x i ∈ G.S)

theorem snakeDirs_card (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (snakeDirs G x).card = G.sDeg x := rfl

theorem directional_partition (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    Disjoint (snakeDirs G x) (exteriorDirs G x) ∧
    snakeDirs G x ∪ exteriorDirs G x = Finset.univ := by
  classical
  constructor
  · unfold snakeDirs exteriorDirs
    rw [Finset.disjoint_filter]
    intro i _ hs hy
    exact (G.mem_Y.mp hy) hs
  · ext i
    by_cases h : F x i ∈ G.S <;> simp [snakeDirs, exteriorDirs, G.mem_Y, h]

theorem directional_ks (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    ks (actualProfile G x) = ∑ i ∈ exteriorDirs G x, (G.yDeg (F x i) : Int) := by
  classical
  rw [profile_ks]
  have he : (exteriorDirs G x).image (F x) = exteriorNbrs G x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, adj_flip x i⟩
    · intro hy
      obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).1⟩, rfl⟩
  rw [← he, Finset.sum_image]
  intro i _ j _ h
  exact flip_inj_coord h

/-- An integer indicator count, avoiding truncated subtraction. -/
theorem incidence_indicator {α : Type*} (A : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ i ∈ A, if P i then (1 : Int) else 0) = ((A.filter P).card : Int) := by
  rw [← Finset.sum_filter]
  simp

/-- Mixed S/Y direction incidences. The second coordinate is a snake direction. -/
@[expose] noncomputable def mixedPorts (G : CubeSubgraph 9)
    (x : Fin 9 → Bool) (i : Fin 9) : Finset (Fin 9) :=
  (snakeDirs G x).filter (fun j => F (F x i) j ∈ G.S)

theorem mixed_row (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hi : i ∈ exteriorDirs G x) :
    ((mixedPorts G x i).card : Int) =
      10 - (G.yDeg x : Int) - (G.yDeg (F x i) : Int) +
        (squarePorts G x i).card := by
  classical
  let D := exteriorDirs G x
  let J := snakeDirs G x
  let P : Fin 9 → Prop := fun j => F (F x i) j ∈ G.S
  have hpart := directional_partition G x
  have htotal : (∑ j ∈ J, if P j then (1 : Int) else 0) +
      (∑ j ∈ D, if P j then (1 : Int) else 0) = (G.sDeg (F x i) : Int) := by
    rw [← Finset.sum_union hpart.1, hpart.2, incidence_indicator]
    rfl
  have hdiag : ¬ P i := by
    dsimp [P]
    rw [flip_self]
    exact G.mem_Y.mp hx
  have hrow : ∀ j ∈ D,
      (if P j then (1 : Int) else 0) +
      (if j ∈ squarePorts G x i then 1 else 0) +
      (if j = i then 1 else 0) = 1 := by
    intro j hj
    have hy : F x j ∈ G.Y := (Finset.mem_filter.mp hj).2
    by_cases hji : j = i
    · subst j
      simp [hdiag, squarePorts]
    · by_cases hs : P j
      · have hs' : F (F x i) j ∈ G.S := hs
        simp [hs, squarePorts, hji, hy, G.mem_Y, hs']
      · have hy' : F (F x i) j ∈ G.Y := G.mem_Y.mpr hs
        simp [hs, squarePorts, hji, hy, hy']
  have hsum := Finset.sum_congr rfl hrow
  simp only [Finset.sum_add_distrib, incidence_indicator, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum
  have hports : D.filter (fun j => j ∈ squarePorts G x i) = squarePorts G x i := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hj => ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2.1⟩, hj⟩⟩
  have hsingle : D.filter (fun j => j = i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hi, h⟩⟩
  rw [hports, hsingle, Finset.card_singleton] at hsum
  rw [incidence_indicator, incidence_indicator] at htotal
  change ((mixedPorts G x i).card : Int) + ((D.filter P).card : Int) =
    (G.sDeg (F x i) : Int) at htotal
  have hd := exteriorDirs_card G x
  change D.card = G.yDeg x at hd
  have hdeg := G.sDeg_add_yDeg (F x i)
  omega

/-- The mixed incidence count is unchanged by transposing the two directions. -/
theorem mixed_transpose (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (∑ i ∈ exteriorDirs G x, ((mixedPorts G x i).card : Int)) =
    ∑ j ∈ snakeDirs G x, ∑ i ∈ exteriorDirs G x,
      if F (F x j) i ∈ G.S then (1 : Int) else 0 := by
  classical
  calc
    _ = ∑ i ∈ exteriorDirs G x, ∑ j ∈ snakeDirs G x,
        if F (F x i) j ∈ G.S then (1 : Int) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [incidence_indicator]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [flip_comm x i j]

/-- Port directions at both ends of a complement square are nonleaves. -/
theorem squarePort_nonleaf (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i j : Fin 9) (hx : x ∈ G.Y) (hi : i ∈ exteriorDirs G x)
    (hj : j ∈ squarePorts G x i) :
    2 ≤ G.yDeg (F x i) ∧ 2 ≤ G.yDeg (F x j) := by
  classical
  have hp := (Finset.mem_filter.mp hj).2
  have hsub1 : ({i,j} : Finset (Fin 9)) ⊆ exteriorDirs G (F x i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [flip_self] using hx⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩
  have hsub2 : ({i,j} : Finset (Fin 9)) ⊆ exteriorDirs G (F x j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hp.2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [flip_self] using hx⟩
  have h1 := Finset.card_le_card hsub1
  have h2 := Finset.card_le_card hsub2
  simpa [hp.1.symm, exteriorDirs_card] using And.intro h1 h2

#print axioms directional_partition
#print axioms directional_ks
#print axioms incidence_indicator
#print axioms mixed_row
#print axioms mixed_transpose
#print axioms squarePort_nonleaf



/-- Total S-neighbour degree at the first S layer, with endpoint marks. -/
theorem snake_layer_degree (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (∑ j ∈ snakeDirs G x, (G.sDeg (F x j) : Int)) =
      2 * (G.sDeg x : Int) - (G.eps1 x : Int) := by
  classical
  have hterm : ∀ j ∈ snakeDirs G x,
      (G.sDeg (F x j) : Int) + (if F x j ∈ G.E0 then 1 else 0) = 2 := by
    intro j hj
    have hs : F x j ∈ G.S := (Finset.mem_filter.mp hj).2
    rw [G.sDeg_of_mem_S hs]
    split <;> simp_all
  have he : ((snakeDirs G x).filter (fun j => F x j ∈ G.E0)).card = G.eps1 x := by
    unfold CubeSubgraph.eps1
    congr 1
    ext j
    simp only [snakeDirs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨G.E0_sub h, h⟩⟩
  have h := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, incidence_indicator, he] at h
  simp [snakeDirs_card, nsmul_eq_mul] at h
  omega

/-- Ordered three-S square incidences, with no diagonal because x is exterior. -/
theorem snake_layer_pairs (G : CubeSubgraph 9) (x : Fin 9 → Bool) (hx : x ∈ G.Y) :
    (∑ j ∈ snakeDirs G x, ∑ i ∈ snakeDirs G x,
      if F (F x j) i ∈ G.S then (1 : Int) else 0) = (G.twoR x : Int) := by
  classical
  let A := (snakeDirs G x).sigma (fun j =>
    (snakeDirs G x).filter (fun i => F (F x j) i ∈ G.S))
  have hc : A.card = G.twoR x := by
    unfold CubeSubgraph.twoR
    apply Finset.card_bij (fun p _ => (p.1, p.2))
    · intro p hp
      simp only [A, Finset.mem_sigma, snakeDirs, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hp.1, hp.2.1, hp.2.2⟩
      intro he
      have hs := hp.2.2
      rw [he, flip_self] at hs
      exact G.mem_Y.mp hx hs
    · intro a _ b _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      cases a
      cases b
      simp_all
    · intro p hp
      refine ⟨⟨p.1,p.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [A, Finset.mem_sigma, snakeDirs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
  calc
    _ = ∑ j ∈ snakeDirs G x,
      (((snakeDirs G x).filter (fun i => F (F x j) i ∈ G.S)).card : Int) := by
        apply Finset.sum_congr rfl
        intro j _
        exact incidence_indicator _ _
    _ = (A.card : Int) := by
      rw [Finset.card_sigma, Nat.cast_sum]
    _ = _ := by rw [hc]

/-- Actual local directional balance, the equality used in localOK. -/
theorem actual_directional_balance (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) :
    2 * (G.rCount x : Int) =
      2 * (9 - (G.yDeg x : Int)) - (G.eps1 x : Int) -
      (G.yDeg x : Int) * (10 - (G.yDeg x : Int)) +
      ks (actualProfile G x) - 2 * (squareCount G x : Int) := by
  classical
  let J := snakeDirs G x
  let D := exteriorDirs G x
  have hp := directional_partition G x
  have hsplit : (∑ j ∈ J, (G.sDeg (F x j) : Int)) =
      (∑ j ∈ J, ∑ i ∈ J, if F (F x j) i ∈ G.S then (1 : Int) else 0) +
      (∑ j ∈ J, ∑ i ∈ D, if F (F x j) i ∈ G.S then (1 : Int) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_union hp.1, hp.2, incidence_indicator]
    rfl
  change (∑ j ∈ snakeDirs G x, (G.sDeg (F x j) : Int)) = _ at hsplit
  rw [snake_layer_degree] at hsplit
  change _ = (∑ j ∈ snakeDirs G x, ∑ i ∈ snakeDirs G x,
    if F (F x j) i ∈ G.S then (1 : Int) else 0) +
    (∑ j ∈ snakeDirs G x, ∑ i ∈ exteriorDirs G x,
      if F (F x j) i ∈ G.S then (1 : Int) else 0) at hsplit
  rw [snake_layer_pairs G x hx, ← mixed_transpose] at hsplit
  have hm : (∑ i ∈ D, ((mixedPorts G x i).card : Int)) =
      (G.yDeg x : Int) * (10 - (G.yDeg x : Int)) -
      ks (actualProfile G x) + 2 * (squareCount G x : Int) := by
    calc
      _ = ∑ i ∈ D, (10 - (G.yDeg x : Int) - (G.yDeg (F x i) : Int) +
          (squarePorts G x i).card) :=
        Finset.sum_congr rfl (fun i hi => mixed_row G x i hx hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        change (D.card : Int) * 10 - (D.card : Int) * (G.yDeg x : Int) -
          (∑ i ∈ exteriorDirs G x, (G.yDeg (F x i) : Int)) +
          (∑ i ∈ exteriorDirs G x, ((squarePorts G x i).card : Int)) = _
        have ht : (∑ i ∈ exteriorDirs G x, ((squarePorts G x i).card : Int)) =
            2 * (squareCount G x : Int) := by exact_mod_cast squarePorts_sum G x
        rw [show D.card = G.yDeg x from exteriorDirs_card G x, ← directional_ks, ht]
        ring
  change (∑ i ∈ exteriorDirs G x, ((mixedPorts G x i).card : Int)) = _ at hm
  rw [hm] at hsplit
  have hdeg := G.sDeg_add_yDeg x
  have hq := G.two_mul_rCount x
  omega

#print axioms snake_layer_degree
#print axioms snake_layer_pairs
#print axioms actual_directional_balance


/- S020: ordinary admissibility; actual finite incidence geometry. -/

/-- Complement directions whose far endpoint is not a leaf. -/
@[expose] def nonleafDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) :=
  (exteriorDirs G x).filter (fun i => 2 ≤ G.yDeg (F x i))

theorem nonleafDirs_card (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) :
    ((nonleafDirs G x).card : Int) =
      (G.yDeg x : Int) - count (actualProfile G x) 1 := by
  classical
  let D := exteriorDirs G x
  let L := D.filter (fun i => G.yDeg (F x i) = 1)
  have hpos : ∀ i ∈ D, 1 ≤ G.yDeg (F x i) := by
    intro i hi
    have hm : i ∈ exteriorDirs G (F x i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [flip_self] using hx⟩
    rw [← exteriorDirs_card]
    exact Finset.card_pos.mpr ⟨i, hm⟩
  have hd : Disjoint (nonleafDirs G x) L := by
    unfold nonleafDirs L D
    rw [Finset.disjoint_filter]
    intro i _ h h'
    omega
  have hu : nonleafDirs G x ∪ L = D := by
    ext i
    simp only [nonleafDirs, L, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hp := hpos i hi
      by_cases h : G.yDeg (F x i) = 1
      · exact Or.inr ⟨hi,h⟩
      · exact Or.inl ⟨hi,by omega⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  have hl := profile_count_directional G x 1
  change count (actualProfile G x) 1 = (L.card : Int) at hl
  rw [exteriorDirs_card] at hc
  omega

theorem squarePorts_subset_nonleaf (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hi : i ∈ exteriorDirs G x) :
    squarePorts G x i ⊆ (nonleafDirs G x).erase i := by
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  exact Finset.mem_erase.mpr ⟨hp.1, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.2.1⟩,
      (squarePort_nonleaf G x i j hx hi hj).2⟩⟩

theorem squarePorts_leaf_zero (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hi : i ∈ exteriorDirs G x)
    (hk : G.yDeg (F x i) = 1) :
    (squarePorts G x i).card = 0 := by
  have h := squarePorts_overlap G x i hx (Finset.mem_filter.mp hi).2
  omega

theorem squarePorts_nonleaf_cap (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hi : i ∈ exteriorDirs G x)
    (hk : 2 ≤ G.yDeg (F x i)) :
    (squarePorts G x i).card + 1 ≤ (nonleafDirs G x).card := by
  have hm : i ∈ nonleafDirs G x := Finset.mem_filter.mpr ⟨hi,hk⟩
  have hc := Finset.card_le_card (squarePorts_subset_nonleaf G x i hx hi)
  have he := Finset.card_erase_add_one hm
  omega


theorem actual_port_bounds (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hx : x ∈ G.Y) (hmem : i ∈ exteriorDirs G x) :
    lo (G.yDeg x) (G.yDeg (F x i)) ≤ ((squarePorts G x i).card : Int) ∧
    ((squarePorts G x i).card : Int) ≤
      hi ((G.yDeg x : Int) - count (actualProfile G x) 1) (G.yDeg (F x i)) := by
  have h := squarePorts_overlap G x i hx (Finset.mem_filter.mp hmem).2
  have hN := nonleafDirs_card G x hx
  have hk : 1 ≤ G.yDeg (F x i) := by omega
  constructor
  · change max 0 ((G.yDeg x : Int) + (G.yDeg (F x i) : Int)-10) ≤
      ((squarePorts G x i).card : Int)
    omega
  · rw [← hN]
    by_cases h1 : G.yDeg (F x i) = 1
    · simp [hi, h1, squarePorts_leaf_zero G x i hx hmem h1]
    · have h2 := squarePorts_nonleaf_cap G x i hx hmem (by omega)
      simp only [hi, beq_iff_eq, h1, if_false]
      change ((squarePorts G x i).card : Int) ≤
        min (((nonleafDirs G x).card : Int)-1) ((G.yDeg (F x i) : Int)-1)
      omega

/-- Mapped sums over all directions, for any degree-dependent integer weight. -/
theorem profile_dir_sum (G : CubeSubgraph 9) (x : Fin 9 → Bool) (f : Nat → Int) :
    ((actualProfile G x).map f).sum =
      ∑ i ∈ exteriorDirs G x, f (G.yDeg (F x i)) := by
  classical
  rw [profile_map_sum]
  have he : (exteriorDirs G x).image (F x) = exteriorNbrs G x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, adj_flip x i⟩
    · intro hy
      obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).1⟩, rfl⟩
  rw [← he, Finset.sum_image]
  intro i _ j _ h
  exact flip_inj_coord h

theorem actual_port_sums (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) :
    ((actualProfile G x).map (lo (G.yDeg x))).sum ≤ 2*(squareCount G x : Int) ∧
    2*(squareCount G x : Int) ≤
      ((actualProfile G x).map (hi ((G.yDeg x : Int)-count (actualProfile G x) 1))).sum := by
  have ht : (∑ i ∈ exteriorDirs G x, ((squarePorts G x i).card : Int)) =
    2*(squareCount G x : Int) := by exact_mod_cast squarePorts_sum G x
  rw [profile_dir_sum, profile_dir_sum, ← ht]
  exact ⟨Finset.sum_le_sum (fun i hm => (actual_port_bounds G x i hx hm).1),
    Finset.sum_le_sum (fun i hm => (actual_port_bounds G x i hx hm).2)⟩

/-- Restriction to the nonleaf ports loses no square incidence. -/
theorem nonleafPorts_sum (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) :
    (∑ i ∈ nonleafDirs G x, ((squarePorts G x i).card : Int)) =
      2*(squareCount G x : Int) := by
  classical
  have ht : (∑ i ∈ exteriorDirs G x, ((squarePorts G x i).card : Int)) =
    2*(squareCount G x : Int) := by exact_mod_cast squarePorts_sum G x
  unfold nonleafDirs
  rw [Finset.sum_filter, ← ht]
  apply Finset.sum_congr rfl
  intro i hm
  by_cases h : 2 ≤ G.yDeg (F x i)
  · simp [h]
  · have hp := squarePorts_overlap G x i hx (Finset.mem_filter.mp hm).2
    have hk : G.yDeg (F x i) = 1 := by omega
    simp [h, squarePorts_leaf_zero G x i hx hm hk]

theorem actual_square_cap (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) :
    (squareCount G x : Int) ≤
      choose2 ((G.yDeg x : Int)-count (actualProfile G x) 1) := by
  have ht := nonleafPorts_sum G x hx
  have hh := nonleafDirs_card G x hx
  have hb : (∑ i ∈ nonleafDirs G x, ((squarePorts G x i).card : Int)) ≤
    ∑ _i ∈ nonleafDirs G x, (((nonleafDirs G x).card : Int)-1) := by
    apply Finset.sum_le_sum
    intro i hm
    have h := squarePorts_nonleaf_cap G x i hx (Finset.mem_filter.mp hm).1
      (Finset.mem_filter.mp hm).2
    omega
  rw [ht] at hb
  simp only [Finset.sum_const, nsmul_eq_mul] at hb
  rw [← hh]
  unfold choose2
  omega

#print axioms nonleafDirs_card
#print axioms actual_port_bounds
#print axioms actual_port_sums
#print axioms actual_square_cap

/-- A pair of adjacent complement leaves is impossible: its two side
    layers form a closed snake subset of size at most 180.  We deliberately
    use a loose product bound, so no binomial enumeration is needed. -/
theorem no_adjacent_leaves (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (i : Fin 9) (hx : x ∈ G.Y) (hy : F x i ∈ G.Y)
    (h1 : G.yDeg x = 1) (h2 : G.yDeg (F x i) = 1) : False := by
  classical
  let y := F x i
  let I := (Finset.univ : Finset (Fin 9)).erase i
  have hside : ∀ v, v ∈ G.Y → F v i ∈ G.Y → G.yDeg v = 1 →
      ∀ j ∈ I, F v j ∈ G.S := by
    intro v hv hv' hd j hj
    have hi : i ∈ exteriorDirs G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩
    have hle : (exteriorDirs G v).card ≤ 1 := by rw [exteriorDirs_card, hd]
    by_contra hn
    have hj' : j ∈ exteriorDirs G v := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, G.mem_Y.mpr hn⟩
    exact (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hle j hj' i hi)
  have hxside := hside x hx hy h1
  have hyside := hside y hy (by simpa [y,flip_self] using hx) h2
  let B (v : Fin 9 → Bool) := I.image (F v)
  let P (v : Fin 9 → Bool) := (Finset.univ.filter (fun a : Fin 9 × Fin 9 =>
    a.1 ∈ I ∧ a.2 ∈ I ∧ a.1 ≠ a.2 ∧ F (F v a.1) a.2 ∈ G.S)).image
      (fun a => F (F v a.1) a.2)
  let T := (B x ∪ B y) ∪ (P x ∪ P y)
  have hB : ∀ v, (∀ j ∈ I, F v j ∈ G.S) → B v ⊆ G.S := by
    intro v hv z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact hv j hj
  have hP : ∀ v, P v ⊆ G.S := by
    intro v z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp ha).2.2.2.2
  have hTS : T ⊆ G.S := Finset.union_subset
    (Finset.union_subset (hB x hxside) (hB y hyside))
    (Finset.union_subset (hP x) (hP y))
  have hIc : I.card = 8 := by simp [I]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hne : T.Nonempty := ⟨F x j, Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))⟩
  have hbase : ∀ v w, w = F v i → v ∈ G.Y →
      B v ⊆ T → B w ⊆ T → P v ⊆ T →
      ∀ z ∈ B v, ∀ k : Fin 9, F z k ∈ G.S → F z k ∈ T := by
    intro v w hw hv hb hb' hp z hz k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    by_cases hkj : k = j
    · subst k
      rw [flip_self] at hk
      exact (G.mem_Y.mp hv hk).elim
    · by_cases hki : k = i
      · subst k
        rw [flip_comm, ← hw]
        exact hb' (Finset.mem_image_of_mem _ hj)
      · exact hp (Finset.mem_image.mpr ⟨(j,k), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hj,Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩,
            (fun h => hkj h.symm),hk⟩,rfl⟩)
  have hpair : ∀ v, B v ⊆ T → ∀ z ∈ P v, ∀ k : Fin 9,
      F z k ∈ G.S → F z k ∈ T := by
    intro v hb z hz k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    have ha' := (Finset.mem_filter.mp ha).2
    exact G.all_nbrs_in_of_two_nbrs hTS ha'.2.2.2
      (hb (Finset.mem_image_of_mem _ ha'.1))
      (hb (Finset.mem_image_of_mem _ ha'.2.1))
      (fun h => ha'.2.2.1 (flip_inj_coord h))
      (adj_symm.mpr (adj_flip _ _))
      (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ _))
      _ hk (adj_flip _ _)
  have hBx : B x ⊆ T := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hBy : B y ⊆ T := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hPx : P x ⊆ T := fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hPy : P y ⊆ T := fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ h)
  have hclosed : ∀ z ∈ T, ∀ k : Fin 9, F z k ∈ G.S → F z k ∈ T := by
    intro z hz k hk
    rcases Finset.mem_union.mp hz with hb | hp
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hbase x y rfl hx hBx hBy hPx z hb k hk
      · exact hbase y x (by simp [y,flip_self]) hy hBy hBx hPy z hb k hk
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hpair x hBx z hp k hk
      · exact hpair y hBy z hp k hk
  have heq := G.closed_subset_eq hTS hne hclosed
  have hBc : ∀ v, (B v).card ≤ 8 := by
    intro v
    have h := Finset.card_image_le (s := I) (f := F v)
    change (I.image (F v)).card ≤ 8
    omega
  have hPc : ∀ v, (P v).card ≤ 81 := by
    intro v
    have h : (P v).card ≤ (Finset.univ : Finset (Fin 9 × Fin 9)).card :=
      le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
    simpa using h
  have ht := Finset.card_union_le (B x ∪ B y) (P x ∪ P y)
  change T.card ≤ _ at ht
  have hb := Finset.card_union_le (B x) (B y)
  have hp := Finset.card_union_le (P x) (P y)
  rw [heq,hcard] at ht
  have hbx := hBc x
  have hby := hBc y
  have hpx := hPc x
  have hpy := hPc y
  omega

#print axioms no_adjacent_leaves

/- S020 independent block: path index geometry, degree-two owners, closure. -/

/-- Active S directions in the three-S square graph. -/
@[expose] def activeDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  (snakeDirs G x).filter (fun i => ∃ j : Fin 9, j ≠ i ∧
    F x j ∈ G.S ∧ F (F x i) j ∈ G.S)

theorem activeDirs_subset (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    activeDirs G x ⊆ snakeDirs G x := Finset.filter_subset _ _

/-- Each ordered three-S square maps to its larger path index and orientation.
    The minimum active index is never an image. No abstract forest axiom. -/
theorem active_direction_cap (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    0 < G.rCount x → G.rCount x + 1 ≤ (activeDirs G x).card := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  change 0 < G.rCount x → G.rCount x + 1 ≤ (activeDirs G x).card
  intro hq
  let index (v : Fin 9 → Bool) : Fin 242 :=
    if h : ∃ a : Fin 242, p a = v then Classical.choose h else 0
  have hindex : ∀ v ∈ G.S, p (index v) = v := by
    intro v hv
    rw [CubeSubgraph.ofSnake_S hp (by decide)] at hv
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hv
    have he : ∃ a : Fin 242, p a = v := ⟨a,ha⟩
    simp only [index, dif_pos he]
    exact Classical.choose_spec he
  let v (i : Fin 9) : Nat := (index (F x i)).val
  let A := Finset.univ.filter (fun a : Fin 9 × Fin 9 =>
    a.1 ≠ a.2 ∧ F x a.1 ∈ G.S ∧ F x a.2 ∈ G.S ∧ F (F x a.1) a.2 ∈ G.S)
  let D := activeDirs G x
  have htwo := G.two_mul_rCount x
  change 2 * G.rCount x = A.card at htwo
  have hends : ∀ a ∈ A, a.1 ∈ D ∧ a.2 ∈ D := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1⟩,
      ⟨a.2,(fun he => h.1 he.symm),h.2.2.1,h.2.2.2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2.1⟩,
      ⟨a.1,h.1,h.2.1,by rw [flip_comm]; exact h.2.2.2⟩⟩⟩
  have hv_inj : Set.InjOn v D := by
    intro a ha b hb h
    have haS := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hbS := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have he : index (F x a) = index (F x b) := Fin.ext h
    apply flip_inj_coord
    rw [← hindex _ haS, ← hindex _ hbS, he]
  have hgap : ∀ a ∈ A, v a.1 + 2 = v a.2 ∨ v a.2 + 2 = v a.1 := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    let c := index (F (F x a.1) a.2)
    have h1 : Adj (p (index (F x a.1))) (p c) := by
      rw [hindex _ h.2.1, show p c = F (F x a.1) a.2 from hindex _ h.2.2.2]
      exact adj_flip _ _
    have h2 : Adj (p (index (F x a.2))) (p c) := by
      rw [hindex _ h.2.2.1, show p c = F (F x a.1) a.2 from hindex _ h.2.2.2,
        flip_comm x a.1 a.2]
      exact adj_flip _ _
    have h1' := (hp.2 _ _).mp h1
    have h2' := (hp.2 _ _).mp h2
    have hn : v a.1 ≠ v a.2 := fun he =>
      h.1 (hv_inj (hends a ha).1 (hends a ha).2 he)
    change (v a.1 + 1 = c.val ∨ c.val + 1 = v a.1) at h1'
    change (v a.2 + 1 = c.val ∨ c.val + 1 = v a.2) at h2'
    omega
  let I := D.image v
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hI : I.Nonempty := ⟨v a.1,Finset.mem_image_of_mem _ (hends a ha).1⟩
  let m := I.min' hI
  let f (a : Fin 9 × Fin 9) : Nat × Bool :=
    if v a.1 < v a.2 then (v a.2,true) else (v a.1,false)
  have hmap : A.image f ⊆ (I.erase m) ×ˢ (Finset.univ : Finset Bool) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    have h1 : v a.1 ∈ I := Finset.mem_image_of_mem _ (hends a ha).1
    have h2 : v a.2 ∈ I := Finset.mem_image_of_mem _ (hends a ha).2
    have hm1 : m ≤ v a.1 := Finset.min'_le I _ h1
    have hm2 : m ≤ v a.2 := Finset.min'_le I _ h2
    have hg := hgap a ha
    by_cases h : v a.1 < v a.2
    · simp only [f,h,if_true,Finset.mem_product,Finset.mem_erase,Finset.mem_univ,and_true]
      exact ⟨by omega,h2⟩
    · simp only [f,h,if_false,Finset.mem_product,Finset.mem_erase,Finset.mem_univ,and_true]
      exact ⟨by omega,h1⟩
  have hf : Set.InjOn f A := by
    intro a ha b hb he
    have hga := hgap a ha
    have hgb := hgap b hb
    have hab : v a.1 = v b.1 ∧ v a.2 = v b.2 := by
      by_cases h1 : v a.1 < v a.2 <;> by_cases h2 : v b.1 < v b.2 <;>
        simp [f,h1,h2] at he <;> omega
    exact Prod.ext (hv_inj (hends a ha).1 (hends b hb).1 hab.1)
      (hv_inj (hends a ha).2 (hends b hb).2 hab.2)
  have hc := Finset.card_le_card hmap
  rw [Finset.card_image_of_injOn hf, Finset.card_product] at hc
  simp at hc
  have hm := Finset.card_erase_add_one (Finset.min'_mem I hI)
  change (I.erase m).card + 1 = I.card at hm
  have hIc : I.card ≤ D.card := Finset.card_image_le
  change G.rCount x + 1 ≤ D.card
  omega

theorem actual_q_range (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    G.rCount x < 9-G.yDeg x+(if G.yDeg x == 9 then 1 else 0) := by
  let G := CubeSubgraph.ofSnake hp (by decide)
  change G.rCount x < 9-G.yDeg x+(if G.yDeg x == 9 then 1 else 0)
  have hd := G.sDeg_add_yDeg x
  have hcap : 0 < G.rCount x → G.rCount x+1 ≤ G.sDeg x := by
    intro h
    have h1 := active_direction_cap p hp x h
    change G.rCount x+1 ≤ (activeDirs G x).card at h1
    have h2 := Finset.card_le_card (activeDirs_subset G x)
    rw [snakeDirs_card] at h2
    omega
  by_cases h : G.yDeg x = 9
  · simp [h]
    by_contra hn
    have hh := hcap (by omega)
    omega
  · simp [h]
    by_cases hq : G.rCount x = 0
    · omega
    · have hh := hcap (by omega)
      omega

/-- Reuse the upstream MIT closed-component argument, specialized to Q9. -/
theorem degreeTwo_unmarked_q_pos (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 2)
    (he : G.eps1 x = 0) : 1 ≤ G.rCount x := by
  have hd := G.sDeg_add_yDeg x
  have hxm : x ∈ G.Ym (9-2) :=
    Finset.mem_filter.mpr ⟨hx,by omega⟩
  have h := G.yn2_twoR_pos (by decide : 5 ≤ 9) (by omega) hxm he
  have ht := G.two_mul_rCount x
  omega

theorem degreeTwo_dirs_eq (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hr : G.yDeg x = 2) (a b : Fin 9) (hab : a ≠ b)
    (ha : F x a ∈ G.Y) (hb : F x b ∈ G.Y) :
    exteriorDirs G x = {a,b} := by
  have hs : ({a,b} : Finset (Fin 9)) ⊆ exteriorDirs G x := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact (Finset.eq_of_subset_of_card_le hs (by rw [exteriorDirs_card,hr,Finset.card_pair hab])).symm

theorem degreeTwo_corner_square (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hr : G.yDeg x = 2) (a b : Fin 9) (hab : a ≠ b)
    (ha : F x a ∈ G.Y) (hb : F x b ∈ G.Y) :
    0 < squareCount G x ↔ F (F x a) b ∈ G.Y := by
  have hD := degreeTwo_dirs_eq G x hr a b hab ha hb
  have hmem : ∀ i, F x i ∈ G.Y → i = a ∨ i = b := by
    intro i hi
    have hh : i ∈ exteriorDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [hD] at hh
    simpa using hh
  have ht := two_mul_squareCount G x
  constructor
  · intro ht'
    obtain ⟨ij,hij⟩ := Finset.card_pos.mp (show 0 < (emptyPairs G x).card by omega)
    have hp := (Finset.mem_filter.mp hij).2
    rcases hmem _ hp.2.1 with h1 | h1 <;>
      rcases hmem _ hp.2.2.1 with h2 | h2
    · exact (hp.1 (h1.trans h2.symm)).elim
    · simpa [h1,h2] using hp.2.2.2
    · simpa [h1,h2,flip_comm] using hp.2.2.2
    · exact (hp.1 (h1.trans h2.symm)).elim
  · intro hc
    have hh : (a,b) ∈ emptyPairs G x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,ha,hb,hc⟩
    have h := Finset.card_pos.mpr ⟨(a,b),hh⟩
    omega

/-- Every unmarked degree-two A site maps into the upstream endpoint-owner set. -/
theorem actual_A_card (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) :
    (G.Y.filter (fun x => G.yDeg x = 2 ∧ G.eps1 x = 0 ∧
      G.rCount x = 1 ∧ squareCount G x = 0)).card ≤ 2 := by
  classical
  let A := G.Y.filter (fun x => G.yDeg x = 2 ∧ G.eps1 x = 0 ∧
      G.rCount x = 1 ∧ squareCount G x = 0)
  let E := (G.Ym (9-2)).filter (fun x =>
    G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by decide) x ∈ G.E0)
  have hs : A ⊆ E := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    have hd := G.sDeg_add_yDeg x
    have hxm : x ∈ G.Ym (9-2) := Finset.mem_filter.mpr ⟨h.1,by omega⟩
    have ht := G.two_mul_rCount x
    have htwo : G.twoR x = 2 := by omega
    obtain ⟨d⟩ := G.yn2_r1_data (by decide : 2 ≤ 9) (by omega) hxm h.2.2.1 htwo
    have hc : F (F x d.p) d.q ∈ G.S := by
      by_contra hn
      have hy := G.mem_Y.mpr hn
      have hh := (degreeTwo_corner_square G x h.2.1 d.p d.q d.hpq d.haY d.hbY).mpr hy
      omega
    have hcE : F (F x d.p) d.q ∈ G.E0 := by
      by_contra hn
      exact d.hc_not_int (Finset.mem_sdiff.mpr ⟨hc,hn⟩)
    exact Finset.mem_filter.mpr ⟨hxm,h.2.2.1,htwo,
      by rw [G.yn2Corner_eq (by decide) hxm d]; exact hcE⟩
  have hA := Finset.card_le_card hs
  have hE := G.Ec_card_le_E0 (by decide : 2 ≤ 9) (by omega)
  change E.card ≤ G.E0.card at hE
  have he := G.E0_card
  simp [hsnake] at he
  exact le_trans hA (he ▸ hE)

/-- The upstream unmarked B local structure already gives the high opposite
    and the two companion degree bounds. -/
theorem unmarked_B_geometry (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 2)
    (he : G.eps1 x = 0) (hq : G.rCount x = 1) (ht : squareCount G x = 1) :
    ∃ a b : Fin 9, a ≠ b ∧ exteriorDirs G x = {a,b} ∧
      F (F x a) b ∈ G.Y ∧ 7 ≤ G.yDeg (F (F x a) b) ∧
      G.yDeg (F x a) + G.yDeg (F x b) = 6 ∧
      2 ≤ G.yDeg (F x a) ∧ 2 ≤ G.yDeg (F x b) ∧
      G.yDeg (F x a) ≤ 4 ∧ G.yDeg (F x b) ≤ 4 := by
  have hd := G.sDeg_add_yDeg x
  have hxm : x ∈ G.Ym (9-2) := Finset.mem_filter.mpr ⟨hx,by omega⟩
  have htwo := G.two_mul_rCount x
  obtain ⟨d⟩ := G.yn2_r1_data (by decide : 2 ≤ 9) (by omega) hxm he (by omega)
  have hc := (degreeTwo_corner_square G x hr d.p d.q d.hpq d.haY d.hbY).mp
    (by omega : 0 < squareCount G x)
  have hdeg := G.yn2_r1_degrees (by decide : 7 ≤ 9) hxm d hc
  dsimp only at hdeg
  have ha := G.sDeg_add_yDeg (F x d.p)
  have hb := G.sDeg_add_yDeg (F x d.q)
  have hc' := G.sDeg_add_yDeg (F (F x d.p) d.q)
  exact ⟨d.p,d.q,d.hpq,degreeTwo_dirs_eq G x hr d.p d.q d.hpq d.haY d.hbY,
    hc,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- At any pure source, each S-base direction has exactly one exterior
    lateral in the three source directions. This is the local four-set
    overlap mechanism, independent of pure-target transport. -/
theorem pure_base_laterals (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 3) (he : G.eps1 x = 0)
    (hq : G.rCount x = 0) (j : Fin 9) (hj : j ∈ snakeDirs G x) :
    ((exteriorDirs G x).filter (fun i => F (F x j) i ∈ G.Y)).card = 1 := by
  classical
  let D := exteriorDirs G x
  let A := snakeDirs G (F x j)
  have hjS := (Finset.mem_filter.mp hj).2
  have hnE : F x j ∉ G.E0 := by
    intro h
    have hm : j ∈ Finset.univ.filter (fun i : Fin 9 => F x i ∈ G.E0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hp := Finset.card_pos.mpr ⟨j,hm⟩
    change 0 < G.eps1 x at hp
    omega
  have hAc : A.card = 2 := by
    dsimp [A]
    rw [snakeDirs_card, G.sDeg_of_mem_S hjS]
    simp [hnE]
  have hsub : A ⊆ D := by
    intro i hi
    have hiS : F (F x j) i ∈ G.S := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,G.mem_Y.mpr ?_⟩
    intro hs
    by_cases hij : i = j
    · subst i
      rw [flip_self] at hiS
      exact G.mem_Y.mp hx hiS
    · have hmem : (j,i) ∈ Finset.univ.filter (fun p : Fin 9 × Fin 9 =>
        p.1 ≠ p.2 ∧ F x p.1 ∈ G.S ∧ F x p.2 ∈ G.S ∧
        F (F x p.1) p.2 ∈ G.S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fun h => hij h.symm),hjS,hs,hiS⟩
      have hpos := Finset.card_pos.mpr ⟨(j,i),hmem⟩
      change 0 < G.twoR x at hpos
      have htwo := G.two_mul_rCount x
      omega
  have hEq : D.filter (fun i => F (F x j) i ∈ G.Y) = D \ A := by
    ext i
    simp [A,snakeDirs,G.mem_Y]
  change (D.filter (fun i => F (F x j) i ∈ G.Y)).card = 1
  rw [hEq, Finset.card_sdiff_of_subset hsub, hAc]
  change G.yDeg x - 2 = 1
  omega

#print axioms active_direction_cap
#print axioms actual_q_range
#print axioms degreeTwo_unmarked_q_pos
#print axioms degreeTwo_corner_square
#print axioms actual_A_card
#print axioms unmarked_B_geometry
#print axioms pure_base_laterals

/- S020: one finite incidence abstraction for all five S009 interval cuts. -/

@[expose] def degreeClassDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :=
  (exteriorDirs G x).filter (fun i => G.yDeg (F x i) = k)

@[expose] noncomputable def classMass (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) : Int :=
  ∑ i ∈ degreeClassDirs G x k, ((squarePorts G x i).card : Int)

@[expose] noncomputable def portMass (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A : Finset (Fin 9)) : Int :=
  ∑ i ∈ A, ((squarePorts G x i).card : Int)

@[expose] noncomputable def blockMass (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A B : Finset (Fin 9)) : Int :=
  ∑ i ∈ A, ∑ j ∈ B, if j ∈ squarePorts G x i then 1 else 0

theorem blockMass_nonneg (G : CubeSubgraph 9) (x : Fin 9 → Bool) (A B : Finset (Fin 9)) :
    0 ≤ blockMass G x A B := by
  unfold blockMass
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> omega

theorem portMass_nonneg (G : CubeSubgraph 9) (x : Fin 9 → Bool) (A : Finset (Fin 9)) :
    0 ≤ portMass G x A := by
  unfold portMass
  exact Finset.sum_nonneg (fun _ _ => by omega)

theorem squarePorts_symm (G : CubeSubgraph 9) (x : Fin 9 → Bool) (i j : Fin 9)
    (hi : i ∈ exteriorDirs G x) (hj : j ∈ exteriorDirs G x) :
    j ∈ squarePorts G x i ↔ i ∈ squarePorts G x j := by
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  simp only [squarePorts,Finset.mem_filter,Finset.mem_univ,true_and,hi',hj',true_and]
  rw [flip_comm x i j]
  exact and_congr_left (fun _ => ne_comm)

theorem blockMass_symm (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A B : Finset (Fin 9)) (ha : A ⊆ exteriorDirs G x) (hb : B ⊆ exteriorDirs G x) :
    blockMass G x A B = blockMass G x B A := by
  unfold blockMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have he := squarePorts_symm G x i j (ha hi) (hb hj)
  by_cases h : j ∈ squarePorts G x i
  · simp [h,he.mp h]
  · have h' : i ∉ squarePorts G x j := fun h' => h (he.mpr h')
    simp [h,h']

theorem blockMass_union_right (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A B C : Finset (Fin 9)) (hd : Disjoint B C) :
    blockMass G x A (B ∪ C) = blockMass G x A B + blockMass G x A C := by
  unfold blockMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union hd)

theorem portMass_union (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A B : Finset (Fin 9)) (hd : Disjoint A B) :
    portMass G x (A ∪ B) = portMass G x A + portMass G x B := by
  unfold portMass
  exact Finset.sum_union hd

theorem blockMass_full (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (A : Finset (Fin 9)) (ha : A ⊆ exteriorDirs G x) :
    blockMass G x A (nonleafDirs G x) = portMass G x A := by
  classical
  unfold blockMass portMass
  apply Finset.sum_congr rfl
  intro i hi
  rw [incidence_indicator]
  have hsub : squarePorts G x i ⊆ nonleafDirs G x :=
    (squarePorts_subset_nonleaf G x i hx (ha hi)).trans (Finset.erase_subset _ _)
  have heq : (nonleafDirs G x).filter (fun j => j ∈ squarePorts G x i) =
      squarePorts G x i := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  rw [heq]

theorem blockMass_diagonal_cap (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (A : Finset (Fin 9)) :
    blockMass G x A A ≤ (A.card : Int)*((A.card : Int)-1) := by
  classical
  unfold blockMass
  calc
    _ ≤ ∑ _i ∈ A, ((A.card : Int)-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hsub : A.filter (fun j => j ∈ squarePorts G x i) ⊆ A.erase i := by
        intro j hj
        have hh := Finset.mem_filter.mp hj
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh.2).2.1,hh.1⟩
      have hc := Finset.card_le_card hsub
      have he := Finset.card_erase_add_one hi
      have hbound : ((A.filter (fun j => j ∈ squarePorts G x i)).card : Int) ≤ (A.card : Int)-1 := by omega
      exact (incidence_indicator A (fun j => j ∈ squarePorts G x i)).trans_le hbound
    _ = _ := by simp [nsmul_eq_mul] <;> ring

theorem portMass_cap (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (A : Finset (Fin 9)) (ha : A ⊆ nonleafDirs G x) :
    portMass G x A ≤ (A.card : Int)*(((nonleafDirs G x).card : Int)-1) := by
  unfold portMass
  calc
    _ ≤ ∑ _i ∈ A, (((nonleafDirs G x).card : Int)-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_filter.mp (ha hi)
      have hc := squarePorts_nonleaf_cap G x i hx h.1 h.2
      omega
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- Split the square graph on H into J and H\J. This yields all
    incidence-capacity bounds, before choosing a degree class. -/
theorem portMass_subset_bounds (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (J : Finset (Fin 9)) (hj : J ⊆ nonleafDirs G x) :
    let H := nonleafDirs G x
    let O := H \ J
    let t := (squareCount G x : Int)
    let s := portMass G x J
    0 ≤ s ∧ s ≤ 2*t ∧
    t-choose2 (O.card : Int) ≤ s ∧
    2*t-(O.card : Int)*((H.card : Int)-1) ≤ s ∧
    s ≤ t+choose2 (J.card : Int) ∧
    s ≤ (J.card : Int)*((H.card : Int)-1) := by
  classical
  let H := nonleafDirs G x
  let O := H \ J
  let t := (squareCount G x : Int)
  let s := portMass G x J
  change 0 ≤ s ∧ s ≤ 2*t ∧
    t-choose2 (O.card : Int) ≤ s ∧
    2*t-(O.card : Int)*((H.card : Int)-1) ≤ s ∧
    s ≤ t+choose2 (J.card : Int) ∧
    s ≤ (J.card : Int)*((H.card : Int)-1)
  have hO : O ⊆ H := Finset.sdiff_subset
  have hH : H ⊆ exteriorDirs G x := Finset.filter_subset _ _
  have hd : Disjoint J O := by
    rw [Finset.disjoint_left]
    intro i hi ho
    exact (Finset.mem_sdiff.mp ho).2 hi
  have hu : J ∪ O = H := by
    ext i
    simp only [O, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hj h
      · exact h.1
    · intro h
      by_cases hi : i ∈ J
      · exact Or.inl hi
      · exact Or.inr ⟨h,hi⟩
  have ht := portMass_union G x J O hd
  rw [hu] at ht
  have htotal : portMass G x H = 2*t := nonleafPorts_sum G x hx
  rw [htotal] at ht
  have hJ := blockMass_union_right G x J J O hd
  rw [hu,blockMass_full G x hx J (hj.trans hH)] at hJ
  have hO' := blockMass_union_right G x O J O hd
  rw [hu,blockMass_full G x hx O (hO.trans hH)] at hO'
  have hsym := blockMass_symm G x J O (hj.trans hH) (hO.trans hH)
  have hJJ := blockMass_diagonal_cap G x J
  have hOO := blockMass_diagonal_cap G x O
  have hJJ0 := blockMass_nonneg G x J J
  have hOO0 := blockMass_nonneg G x O O
  have hs0 := portMass_nonneg G x J
  have ho0 := portMass_nonneg G x O
  have hsCap := portMass_cap G x hx J hj
  have hoCap := portMass_cap G x hx O hO
  change 2*t = s + portMass G x O at ht
  change s = _ at hJ
  change 0 ≤ s at hs0
  change s ≤ (J.card : Int)*((H.card : Int)-1) at hsCap
  change portMass G x O ≤ (O.card : Int)*((H.card : Int)-1) at hoCap
  unfold choose2
  omega

theorem classMass_zero_leaf (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) : classMass G x 1 = 0 := by
  unfold classMass
  calc
    _ = ∑ _i ∈ degreeClassDirs G x 1, (0 : Int) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_filter.mp hi
      rw [squarePorts_leaf_zero G x i hx h.1 h.2]
      rfl
    _ = _ := by simp

/-- Both S009 interval envelopes for every actual degree class. -/
theorem actual_interval_bounds (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (k : Nat) :
    lower (G.yDeg x) k (actualProfile G x) (squareCount G x : Int) ≤ classMass G x k ∧
    classMass G x k ≤ upper (G.yDeg x) k (actualProfile G x) (squareCount G x : Int) := by
  classical
  let J := degreeClassDirs G x k
  let H := nonleafDirs G x
  let n := count (actualProfile G x) k
  let h := (G.yDeg x : Int)-count (actualProfile G x) 1
  let t := (squareCount G x : Int)
  have hn : n = (J.card : Int) := profile_count_directional G x k
  have hh : (H.card : Int) = h := nonleafDirs_card G x hx
  change lower (G.yDeg x) k (actualProfile G x) t ≤ classMass G x k ∧
    classMass G x k ≤ upper (G.yDeg x) k (actualProfile G x) t
  by_cases hz : n = 0
  · have hc : J.card = 0 := by omega
    have hJ : J = ∅ := Finset.card_eq_zero.mp hc
    have hmass : classMass G x k = 0 := by
      change portMass G x J = 0
      simp [portMass,hJ]
    simp [lower,upper,show count (actualProfile G x) k = 0 from hz,hmass]
  · by_cases hk : k = 1
    · subst k
      simp [lower,upper,classMass_zero_leaf G x hx]
    · have hJ : J ⊆ H := by
        intro i hi
        have hmem := Finset.mem_filter.mp hi
        have ho := squarePorts_overlap G x i hx (Finset.mem_filter.mp hmem.1).2
        exact Finset.mem_filter.mpr ⟨hmem.1,by omega⟩
      have hO : (((H \ J).card : Nat) : Int) = h-n := by
        have hc := Finset.card_sdiff_add_card_eq_card hJ
        omega
      have hb := portMass_subset_bounds G x hx J hJ
      dsimp only at hb
      change 0 ≤ classMass G x k ∧ classMass G x k ≤ 2*t ∧
        t-choose2 ((H \ J).card : Int) ≤ classMass G x k ∧
        2*t-((H \ J).card : Int)*((H.card : Int)-1) ≤ classMass G x k ∧
        classMass G x k ≤ t+choose2 (J.card : Int) ∧
        classMass G x k ≤ (J.card : Int)*((H.card : Int)-1) at hb
      rw [hO,hh,← hn] at hb
      have hlo : n*lo (G.yDeg x) k ≤ classMass G x k := by
        calc
          _ = ∑ _i ∈ J, lo (G.yDeg x) k := by simp [hn,nsmul_eq_mul]
          _ ≤ classMass G x k := by
            unfold classMass
            apply Finset.sum_le_sum
            intro i hi
            have hm := Finset.mem_filter.mp hi
            have hb := (actual_port_bounds G x i hx hm.1).1
            rwa [hm.2] at hb
      have hremote : classMass G x k ≤ n*((k : Int)-1) := by
        calc
          _ ≤ ∑ _i ∈ J, ((k : Int)-1) := by
            unfold classMass
            apply Finset.sum_le_sum
            intro i hi
            have hm := Finset.mem_filter.mp hi
            have ho := squarePorts_overlap G x i hx (Finset.mem_filter.mp hm.1).2
            omega
          _ = _ := by simp [hn,nsmul_eq_mul] <;> ring
      have hz' : count (actualProfile G x) k ≠ 0 := hz
      have hg : (count (actualProfile G x) k == 0 || k == 1) = false := by simp [hz',hk]
      simp only [lower,upper,hg,Bool.false_eq_true,if_false]
      change max (max 0 (t-choose2 (h-n)))
          (max (2*t-(h-n)*(h-1)) (n*lo (G.yDeg x) k)) ≤ classMass G x k ∧
        classMass G x k ≤ min (min (2*t) (n*(h-1))) (min (n*((k : Int)-1)) (t+choose2 n))
      omega

/-- The directional square mass on a fixed cube direction is preserved
    when the endpoints and their degree classes are reversed. -/
theorem classMass_direction_reverse (G : CubeSubgraph 9) (i : Fin 9) (a b : Nat) :
    (∑ x ∈ G.Y, if F x i ∈ G.Y ∧ G.yDeg x = a ∧ G.yDeg (F x i) = b
      then ((squarePorts G x i).card : Int) else 0) =
    ∑ x ∈ G.Y, if F x i ∈ G.Y ∧ G.yDeg x = b ∧ G.yDeg (F x i) = a
      then ((squarePorts G x i).card : Int) else 0 := by
  classical
  let A := G.Y.filter (fun x => F x i ∈ G.Y ∧ G.yDeg x = a ∧ G.yDeg (F x i) = b)
  let B := G.Y.filter (fun x => F x i ∈ G.Y ∧ G.yDeg x = b ∧ G.yDeg (F x i) = a)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ x ∈ A, ((squarePorts G x i).card : Int)) =
    ∑ x ∈ B, ((squarePorts G x i).card : Int)
  have he : A.image (fun x => F x i) = B := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have h := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h.2.1,by rw [flip_self]; exact ⟨h.1,h.2.2.2,h.2.2.1⟩⟩
    · intro hz
      have h := Finset.mem_filter.mp hz
      exact Finset.mem_image.mpr ⟨F z i,Finset.mem_filter.mpr
        ⟨h.2.1,by rw [flip_self]; exact ⟨h.1,h.2.2.2,h.2.2.1⟩⟩,flip_self z i⟩
  rw [← he,Finset.sum_image]
  · exact Finset.sum_congr rfl (fun x _ => by rw [squarePorts_flip])
  · intro x _ y _ h
    exact flip_inj_vert h

theorem classMass_global_reverse (G : CubeSubgraph 9) (a b : Nat) :
    (∑ x ∈ G.Y, if G.yDeg x = a then classMass G x b else 0) =
      ∑ x ∈ G.Y, if G.yDeg x = b then classMass G x a else 0 := by
  classical
  have hExpand : ∀ a b : Nat,
      (∑ x ∈ G.Y, if G.yDeg x = a then classMass G x b else 0) =
      ∑ i : Fin 9, ∑ x ∈ G.Y,
        if F x i ∈ G.Y ∧ G.yDeg x = a ∧ G.yDeg (F x i) = b
          then ((squarePorts G x i).card : Int) else 0 := by
    intro a b
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hd : G.yDeg x = a
    · simp only [hd,if_true,true_and,classMass,degreeClassDirs,exteriorDirs,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : F x i ∈ G.Y <;> by_cases h' : G.yDeg (F x i) = b <;> simp [h,h']
    · simp [hd]
  rw [hExpand a b,hExpand b a]
  exact Finset.sum_congr rfl (fun i _ => classMass_direction_reverse G i a b)

/-- Every ordered degree interval cut, including the five required by S009. -/
theorem actual_interval_cut (G : CubeSubgraph 9) (a b : Nat) :
    (∑ x ∈ G.Y, cut (G.yDeg x) a b (actualProfile G x) (squareCount G x : Int)) ≤ 0 := by
  classical
  have hL : (∑ x ∈ G.Y, if G.yDeg x == a then
      lower (G.yDeg x) b (actualProfile G x) (squareCount G x : Int) else 0) ≤
      ∑ x ∈ G.Y, if G.yDeg x = a then classMass G x b else 0 := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : G.yDeg x = a
    · simpa [h] using (actual_interval_bounds G x hx b).1
    · simp [h]
  have hU : (∑ x ∈ G.Y, if G.yDeg x = b then classMass G x a else 0) ≤
      ∑ x ∈ G.Y, if G.yDeg x == b then
        upper (G.yDeg x) a (actualProfile G x) (squareCount G x : Int) else 0 := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : G.yDeg x = b
    · simpa [h] using (actual_interval_bounds G x hx a).2
    · simp [h]
  rw [classMass_global_reverse G a b] at hL
  unfold cut
  rw [Finset.sum_sub_distrib]
  omega

#print axioms portMass_subset_bounds
#print axioms actual_interval_bounds
#print axioms classMass_global_reverse
#print axioms actual_interval_cut

/- S020: marked degree-two exclusion and pure triple-family capacity. -/

theorem base_S_dirs_subset (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hq : G.rCount x = 0) (j : Fin 9) (hj : j ∈ snakeDirs G x) :
    snakeDirs G (F x j) ⊆ exteriorDirs G x := by
  intro i hi
  have hjS := (Finset.mem_filter.mp hj).2
  have hiS := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,G.mem_Y.mpr ?_⟩
  intro hs
  by_cases hij : i = j
  · subst i
    rw [flip_self] at hiS
    exact G.mem_Y.mp hx hiS
  · have hm : (j,i) ∈ Finset.univ.filter (fun p : Fin 9 × Fin 9 =>
      p.1 ≠ p.2 ∧ F x p.1 ∈ G.S ∧ F x p.2 ∈ G.S ∧
      F (F x p.1) p.2 ∈ G.S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fun h => hij h.symm),hjS,hs,hiS⟩
    have hp := Finset.card_pos.mpr ⟨(j,i),hm⟩
    change 0 < G.twoR x at hp
    have ht := G.two_mul_rCount x
    omega

theorem endpoint_neighbor_unique (G : CubeSubgraph 9) (v w z : Fin 9 → Bool)
    (hv : v ∈ G.E0) (hw : w ∈ G.S) (hz : z ∈ G.S)
    (hvw : Adj v w) (hvz : Adj v z) : w = z := by
  classical
  have hdeg := G.deg_eq v (G.E0_sub hv)
  simp [hv] at hdeg
  have hc : (G.S.filter (Adj v)).card ≤ 1 := by omega
  exact Finset.card_le_one.mp hc w (Finset.mem_filter.mpr ⟨hw,hvw⟩)
    z (Finset.mem_filter.mpr ⟨hz,hvz⟩)

/-- A connected induced path cannot have two endpoint vertices linked by
    a four-vertex S chain unless its whole vertex set is of size at most four. -/
theorem endpoint_chain_four (G : CubeSubgraph 9) (a b c d : Fin 9 → Bool)
    (ha : a ∈ G.E0) (hd : d ∈ G.E0) (hb : b ∈ G.S) (hc : c ∈ G.S)
    (hab : Adj a b) (hbc : Adj b c) (hcd : Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) : G.S.card ≤ 4 := by
  classical
  let T : Finset (Fin 9 → Bool) := {a,b,c,d}
  have ha' : a ∈ T := by simp [T]
  have hb' : b ∈ T := by simp [T]
  have hc' : c ∈ T := by simp [T]
  have hd' : d ∈ T := by simp [T]
  have hTS : T ⊆ G.S := by
    intro u hu
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact G.E0_sub ha
    · exact hb
    · exact hc
    · exact G.E0_sub hd
  have hclosed : ∀ u ∈ T, ∀ v ∈ G.S, Adj u v → v ∈ T := by
    intro u hu v hv hadj
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have he := endpoint_neighbor_unique G u b v ha hb hv hab hadj
      exact he ▸ hb'
    · exact G.all_nbrs_in_of_two_nbrs hTS hb ha' hc' hac
        (adj_symm.mpr hab) hbc v hv hadj
    · exact G.all_nbrs_in_of_two_nbrs hTS hc hb' hd' hbd
        (adj_symm.mpr hbc) hcd v hv hadj
    · have he := endpoint_neighbor_unique G u c v hd hc hv (adj_symm.mpr hcd) hadj
      exact he ▸ hc'
  have heq := G.connected T hTS ⟨a,ha'⟩ hclosed
  have h1 := Finset.card_insert_le a ({b,c,d} : Finset (Fin 9 → Bool))
  have h2 := Finset.card_insert_le b ({c,d} : Finset (Fin 9 → Bool))
  have h3 := Finset.card_insert_le c ({d} : Finset (Fin 9 → Bool))
  simp only [Finset.card_singleton] at h3
  change T.card ≤ _ at h1
  rw [heq] at h1
  omega

/-- Marked r=2,q=0 sites necessarily have an exterior opposite corner.
    The proof also yields its degree >=8 and the (2,3) companions. -/
theorem marked_degreeTwo_geometry (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 2)
    (he : G.eps1 x = 1) (hq : G.rCount x = 0) :
    ∃ a b : Fin 9, a ≠ b ∧ exteriorDirs G x = {a,b} ∧
      F (F x a) b ∈ G.Y ∧ 8 ≤ G.yDeg (F (F x a) b) ∧ squareCount G x = 1 ∧
      G.yDeg (F x a) + G.yDeg (F x b) = 5 ∧
      2 ≤ G.yDeg (F x a) ∧ 2 ≤ G.yDeg (F x b) := by
  classical
  let D := exteriorDirs G x
  have hDc : D.card = 2 := by rw [show D.card = G.yDeg x from exteriorDirs_card G x,hr]
  obtain ⟨a,b,hab,hD⟩ := Finset.card_eq_two.mp hDc
  let c := F (F x a) b
  have haY : F x a ∈ G.Y := by
    have hm : a ∈ D := by simp [hD]
    exact (Finset.mem_filter.mp hm).2
  have hbY : F x b ∈ G.Y := by
    have hm : b ∈ D := by simp [hD]
    exact (Finset.mem_filter.mp hm).2
  let E := Finset.univ.filter (fun j : Fin 9 => F x j ∈ G.E0)
  have hEc : E.card = 1 := he
  obtain ⟨j0,hE⟩ := Finset.card_eq_one.mp hEc
  have h0E : F x j0 ∈ G.E0 := by
    have hm : j0 ∈ E := by simp [hE]
    exact (Finset.mem_filter.mp hm).2
  have h0S := G.E0_sub h0E
  have h0a : j0 ≠ a := fun h => G.mem_Y.mp haY (h ▸ h0S)
  have h0b : j0 ≠ b := fun h => G.mem_Y.mp hbY (h ▸ h0S)
  have h0J : j0 ∈ snakeDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0S⟩
  have h0nb : (snakeDirs G (F x j0)).card = 1 := by
    rw [snakeDirs_card,G.sDeg_of_mem_S h0S]
    simp [h0E]
  have hca : F c a = F x b := by
    dsimp [c]
    rw [flip_comm (F x a) b a,flip_self]
  have hcb : F c b = F x a := by simp [c,flip_self]
  have htr : ∀ j, F c j = F (F (F x j) a) b := by
    intro j
    dsimp [c]
    rw [flip_comm (F x a) b j,flip_comm x a j]
  have hout : ∀ j : Fin 9, j ≠ j0 → F c j ∈ G.Y := by
    intro j hj
    by_cases hja : j = a
    · simpa [hja,hca] using hbY
    · by_cases hjb : j = b
      · simpa [hjb,hcb] using haY
      · have hjS : F x j ∈ G.S := by
          by_contra hn
          have hm : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.mem_Y.mpr hn⟩
          rw [hD] at hm
          simp [hja,hjb] at hm
        have hjJ : j ∈ snakeDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjS⟩
        have hE' : F x j ∉ G.E0 := by
          intro he'
          have hm : j ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩
          rw [hE] at hm
          exact hj (Finset.mem_singleton.mp hm)
        have hsc : (snakeDirs G (F x j)).card = 2 := by
          rw [snakeDirs_card,G.sDeg_of_mem_S hjS]
          simp [hE']
        have hsub := base_S_dirs_subset G x hx hq j hjJ
        have heq : snakeDirs G (F x j) = D :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hal : F (F x j) a ∈ G.S := by
          have hm : a ∈ snakeDirs G (F x j) := by rw [heq,hD]; simp
          exact (Finset.mem_filter.mp hm).2
        have hbl : F (F x j) b ∈ G.S := by
          have hm : b ∈ snakeDirs G (F x j) := by rw [heq,hD]; simp
          exact (Finset.mem_filter.mp hm).2
        rw [htr]
        exact G.mem_Y.mpr (G.no_four_cycle (by omega) hab hjS hal hbl)
  have hcsub : snakeDirs G c ⊆ {j0} := by
    intro j hj
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact G.mem_Y.mp (hout j hn) (Finset.mem_filter.mp hj).2
  have hcs : G.sDeg c ≤ 1 := by
    have h := Finset.card_le_card hcsub
    rw [snakeDirs_card,Finset.card_singleton] at h
    exact h
  have hcY : c ∈ G.Y := by
    apply G.mem_Y.mpr
    intro hcS
    have hcdeg := G.sDeg_of_mem_S hcS
    have hcE : c ∈ G.E0 := by
      by_contra h
      simp [h] at hcdeg
      omega
    have hceq : snakeDirs G c = {j0} :=
      Finset.eq_of_subset_of_card_le hcsub (by
        rw [Finset.card_singleton,snakeDirs_card,hcdeg]
        simp [hcE])
    have hzS : F c j0 ∈ G.S := by
      have hm : j0 ∈ snakeDirs G c := by rw [hceq]; simp
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (snakeDirs G (F x j0)).card by omega)
    have hwS := (Finset.mem_filter.mp hi).2
    have hiD : i ∈ D := base_S_dirs_subset G x hx hq j0 h0J hi
    rw [hD] at hiD
    simp only [Finset.mem_insert,Finset.mem_singleton] at hiD
    have hwz : Adj (F (F x j0) i) (F c j0) := by
      rw [htr]
      rcases hiD with hiA | hiB
      · rw [hiA]
        exact adj_flip _ _
      · rw [hiB,flip_comm (F x j0) a b]
        exact adj_flip _ _
    have hxne : x ≠ c := by
      intro hn
      have h := congrArg (fun v => F v b) hn
      change F x b = F (F (F x a) b) b at h
      rw [flip_self] at h
      exact hab (flip_inj_coord h.symm)
    have hne1 : F x j0 ≠ F c j0 := fun h => hxne (flip_inj_vert h)
    have hne2 : F (F x j0) i ≠ c := by
      intro h
      have h0i : j0 ≠ i := by rcases hiD with rfl | rfl <;> assumption
      have h' := flip_eq_flip_iff h0i hab h
      rcases h' with h' | h'
      · exact h0a h'.1
      · exact h0b h'.1
    have hsmall := endpoint_chain_four G (F x j0) (F (F x j0) i) (F c j0) c
      h0E hcE hwS hzS (adj_flip _ _) hwz (adj_symm.mpr (adj_flip _ _)) hne1 hne2
    omega
  have hcdeg := G.sDeg_add_yDeg c
  have htpos := (degreeTwo_corner_square G x hr a b hab haY hbY).mpr hcY
  have htcap : 2*squareCount G x ≤ 2 := by
    rw [← squarePorts_sum]
    calc
      _ ≤ ∑ _i ∈ D, (1 : Nat) := by
        apply Finset.sum_le_sum
        intro i hi
        have ho := squarePorts_overlap G x i hx (Finset.mem_filter.mp hi).2
        omega
      _ = 2 := by simp [hDc]
  have ht : squareCount G x = 1 := by omega
  have hbal := actual_directional_balance G x hx
  have hks := directional_ks G x
  change ks (actualProfile G x) = ∑ i ∈ D, (G.yDeg (F x i) : Int) at hks
  rw [hD] at hks
  simp [hab] at hks
  have hpa : a ∈ exteriorDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,haY⟩
  have hpb : b ∈ squarePorts G x a := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hab.symm,hbY,hcY⟩
  have hl := squarePort_nonleaf G x a b hx hpa hpb
  have hh : 8 ≤ G.yDeg c := by omega
  have hsum : G.yDeg (F x a) + G.yDeg (F x b) = 5 := by
    norm_num [hr,he,hq,ht] at hbal
    change ks (actualProfile G x) = (G.yDeg (F x a) : Int) + (G.yDeg (F x b) : Int) at hks
    omega
  exact ⟨a,b,hab,hD,hcY,hh,ht,hsum,hl.1,hl.2⟩

/-- A family of three-sets on five available directions with at most two
    triples per four-set has at most five members. Counting missing
    directions avoids enumeration of source configurations. -/
theorem triple_family_five_cap {α : Type*} [DecidableEq α]
    (D : Finset α) (T : Finset (Finset α))
    (hD : D.card = 5)
    (hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 3)
    (hfour : ∀ B ⊆ D, B.card = 4 → (T.filter (fun A => A ⊆ B)).card ≤ 2) :
    T.card ≤ 5 := by
  classical
  have hrow : ∀ i ∈ D, (T.filter (fun A => i ∉ A)).card ≤ 2 := by
    intro i hi
    have h4 : (D.erase i).card = 4 := by
      have he := Finset.card_erase_add_one hi
      omega
    have hb := hfour (D.erase i) (Finset.erase_subset _ _) h4
    have hEq : T.filter (fun A => i ∉ A) = T.filter (fun A => A ⊆ D.erase i) := by
      ext A
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hA,hn⟩
        exact ⟨hA,fun j hj => Finset.mem_erase.mpr
          ⟨fun h => hn (h ▸ hj),(hT A hA).1 hj⟩⟩
      · rintro ⟨hA,hs⟩
        exact ⟨hA,fun h => (Finset.mem_erase.mp (hs h)).1 rfl⟩
    rwa [hEq]
  have hcol : ∀ A ∈ T, (D.filter (fun i => i ∉ A)).card = 2 := by
    intro A hA
    have hEq : D.filter (fun i => i ∉ A) = D \ A := by
      ext i
      simp
    rw [hEq,Finset.card_sdiff_of_subset (hT A hA).1,hD,(hT A hA).2]
  have hswap : (∑ i ∈ D, ((T.filter (fun A => i ∉ A)).card : Int)) =
      ∑ A ∈ T, ((D.filter (fun i => i ∉ A)).card : Int) := by
    simp_rw [← incidence_indicator]
    exact Finset.sum_comm
  have hupper : (∑ i ∈ D, ((T.filter (fun A => i ∉ A)).card : Int)) ≤ 10 := by
    calc
      _ ≤ ∑ _i ∈ D, (2 : Int) := by
        apply Finset.sum_le_sum
        intro i hi
        exact_mod_cast hrow i hi
      _ = 10 := by simp [hD,nsmul_eq_mul]
  have hsum : (∑ A ∈ T, ((D.filter (fun i => i ∉ A)).card : Int)) = (T.card : Int)*2 := by
    calc
      _ = ∑ _A ∈ T, (2 : Int) := by
        apply Finset.sum_congr rfl
        intro A hA
        exact_mod_cast hcol A hA
      _ = _ := by simp [nsmul_eq_mul]
  omega

#print axioms base_S_dirs_subset
#print axioms endpoint_chain_four
#print axioms marked_degreeTwo_geometry
#print axioms triple_family_five_cap

/-- Membership in the actual sorted degree multiset is directional membership. -/
theorem profile_mem_direction (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    k ∈ actualProfile G x ↔ ∃ i ∈ exteriorDirs G x, G.yDeg (F x i) = k := by
  classical
  rw [profile_mem]
  constructor
  · rintro ⟨y,hy,hk⟩
    have h := Finset.mem_filter.mp hy
    obtain ⟨i,rfl⟩ := adj_iff_exists_flip.mp h.2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,hk⟩
  · rintro ⟨i,hi,hk⟩
    exact ⟨F x i,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,adj_flip _ _⟩,hk⟩

theorem profile_pair (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool) (hr : G.yDeg x = 2) :
    ∃ a b : Nat, actualProfile G x = [a,b] ∧ a ≤ b := by
  have hlen := profile_length G x
  rw [hr] at hlen
  have hs := profile_sorted G hcard hsnake x
  cases hK : actualProfile G x with
  | nil => simp [hK] at hlen
  | cons a L =>
    cases L with
    | nil => simp [hK] at hlen
    | cons b L =>
      have hlen' : (a :: b :: L).length = 2 := by
        simpa only [hK] using (profile_length G x).trans hr
      have h0 : L.length = 0 := by simp only [List.length_cons] at hlen'; omega
      have hn : L = [] := List.length_eq_zero_iff.mp h0
      subst L
      rw [hK] at hs
      change 1 ≤ a ∧ a ≤ 9 ∧ a ≤ b ∧ b ≤ 9 ∧ True at hs
      exact ⟨a,b,rfl,hs.2.2.1⟩

theorem unmarked_B_profile (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 2) (he : G.eps1 x = 0)
    (hq : G.rCount x = 1) (ht : squareCount G x = 1) :
    actualProfile G x = [2,4] ∨ actualProfile G x = [3,3] := by
  obtain ⟨i,j,hij,hD,hc,hhigh,hsum,hi,hj,hi',hj'⟩ :=
    unmarked_B_geometry G hcard x hx hr he hq ht
  obtain ⟨a,b,hK,hab⟩ := profile_pair G hcard hsnake x hr
  have hbound : ∀ k ∈ actualProfile G x, 2 ≤ k ∧ k ≤ 4 := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := (profile_mem_direction G x k).mp hk
    rw [hD] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨hi,hi'⟩
    · exact ⟨hj,hj'⟩
  have ha := hbound a (by rw [hK]; simp)
  have hb := hbound b (by rw [hK]; simp)
  have hks := directional_ks G x
  rw [hD,hK] at hks
  simp [ks,hij] at hks
  have hsum' : a + b = 6 := by omega
  have hcases : (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl hK
  · exact Or.inr hK

theorem marked_B_profile (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 2) (he : G.eps1 x = 1)
    (hq : G.rCount x = 0) :
    squareCount G x = 1 ∧ actualProfile G x = [2,3] := by
  obtain ⟨i,j,hij,hD,hc,hhigh,ht,hsum,hi,hj⟩ :=
    marked_degreeTwo_geometry G hcard x hx hr he hq
  obtain ⟨a,b,hK,hab⟩ := profile_pair G hcard hsnake x hr
  have hbound : ∀ k ∈ actualProfile G x, 2 ≤ k := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := (profile_mem_direction G x k).mp hk
    rw [hD] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have ha := hbound a (by rw [hK]; simp)
  have hb := hbound b (by rw [hK]; simp)
  have hks := directional_ks G x
  rw [hD,hK] at hks
  simp [ks,hij] at hks
  have hsum' : a + b = 5 := by omega
  have ha' : a = 2 := by omega
  have hb' : b = 3 := by omega
  subst a
  subst b
  exact ⟨ht,hK⟩

set_option maxHeartbeats 2000000 in
/-- Actual local admissibility, including the ordinary and special r=2
    profile filters. No hypothesis of localOK is assumed. -/
theorem actual_localOK (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool) (hx : x ∈ G.Y) :
    localOK (G.yDeg x) (actualProfile G x) (G.eps1 x : Int)
      (G.rCount x : Int) (squareCount G x : Int) = true := by
  let r := G.yDeg x
  let K := actualProfile G x
  let e := (G.eps1 x : Int)
  let q := (G.rCount x : Int)
  let t := (squareCount G x : Int)
  let h := (r : Int)-count K 1
  change localOK r K e q t = true
  have hleaf : ¬(r = 1 ∧ K = [1]) := by
    rintro ⟨hr,hK⟩
    have hm : 1 ∈ K := by rw [hK]; simp
    obtain ⟨i,hi,hk⟩ := (profile_mem_direction G x 1).mp hm
    exact no_adjacent_leaves G hcard x i hx (Finset.mem_filter.mp hi).2 hr hk
  have ht : 0 ≤ t ∧ t ≤ choose2 h :=
    ⟨by dsimp [t]; omega,actual_square_cap G x hx⟩
  have hports : K.all (fun k => decide (lo r k ≤ hi h k)) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨i,hi',rfl⟩ := (profile_mem_direction G x k).mp hk
    have hh := actual_port_bounds G x i hx hi'
    exact decide_eq_true (le_trans hh.1 hh.2)
  have hsum : (K.map (lo r)).sum ≤ 2*t ∧
      2*t ≤ (K.map (hi h)).sum := actual_port_sums G x hx
  have hbal : 2*q = 2*(9-(r : Int))-e-(r : Int)*(10-(r : Int))+ks K-2*t :=
    actual_directional_balance G x hx
  have htrap : ¬(r = 2 ∧ e = 0 ∧ q = 0) := by
    rintro ⟨hr,he,hq⟩
    have he' : G.eps1 x = 0 := by change (G.eps1 x : Int) = 0 at he; exact_mod_cast he
    have hq' : G.rCount x = 0 := by change (G.rCount x : Int) = 0 at hq; exact_mod_cast hq
    have hh := degreeTwo_unmarked_q_pos G hcard x hx hr he'
    omega
  have hC : ¬(r = 2 ∧ e = 1 ∧ q = 0 ∧ t = 0) := by
    rintro ⟨hr,he,hq,ht⟩
    have he' : G.eps1 x = 1 := by change (G.eps1 x : Int) = 1 at he; exact_mod_cast he
    have hq' : G.rCount x = 0 := by change (G.rCount x : Int) = 0 at hq; exact_mod_cast hq
    have ht' : squareCount G x = 0 := by change (squareCount G x : Int) = 0 at ht; exact_mod_cast ht
    have hh := (marked_B_profile G hcard hsnake x hx hr he' hq').1
    omega
  have hu : (r == 2 && e == 0 && q == 1 && t == 1) = true →
      K = [2,4] ∨ K = [3,3] := by
    intro hu'
    simp only [Bool.and_eq_true,beq_iff_eq] at hu'
    obtain ⟨⟨⟨hr,he⟩,hq⟩,ht⟩ := hu'
    exact unmarked_B_profile G hcard hsnake x hx hr (by change (G.eps1 x : Int) = 0 at he; exact_mod_cast he)
      (by change (G.rCount x : Int) = 1 at hq; exact_mod_cast hq)
      (by change (squareCount G x : Int) = 1 at ht; exact_mod_cast ht)
  have hz : (r == 2 && e == 1 && q == 0 && t == 1) = true → K = [2,3] := by
    intro hz'
    simp only [Bool.and_eq_true,beq_iff_eq] at hz'
    obtain ⟨⟨⟨hr,he⟩,hq⟩,_⟩ := hz'
    exact (marked_B_profile G hcard hsnake x hx hr
      (by change (G.eps1 x : Int) = 1 at he; exact_mod_cast he)
      (by change (G.rCount x : Int) = 0 at hq; exact_mod_cast hq)).2
  have hleafB : (!(r == 1 && K == [1])) = true := by
    cases hV : (r == 1 && K == [1])
    · rfl
    · exact (hleaf (by simpa only [Bool.and_eq_true,beq_iff_eq] using hV)).elim
  have htrapB : (!(r == 2 && e == 0 && q == 0)) = true := by
    cases hV : (r == 2 && e == 0 && q == 0)
    · rfl
    · exact (htrap (by simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using hV)).elim
  have hCB : (!(r == 2 && e == 1 && q == 0 && t == 0)) = true := by
    cases hV : (r == 2 && e == 1 && q == 0 && t == 0)
    · rfl
    · exact (hC (by simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using hV)).elim
  have huB : (!(r == 2 && e == 0 && q == 1 && t == 1) || K == [2,4] || K == [3,3]) = true := by
    cases hU : (r == 2 && e == 0 && q == 1 && t == 1)
    · simp
    · rcases hu hU with hK | hK <;> simp [hK]
  have hzB : (!(r == 2 && e == 1 && q == 0 && t == 1) || K == [2,3]) = true := by
    cases hZ : (r == 2 && e == 1 && q == 0 && t == 1)
    · simp
    · simp [hz hZ]
  unfold localOK
  change (!(r == 1 && K == [1]) && decide (0 ≤ t ∧ t ≤ choose2 h) &&
    K.all (fun k => decide (lo r k ≤ hi h k)) &&
    decide ((K.map (lo r)).sum ≤ 2*t ∧ 2*t ≤ (K.map (hi h)).sum) &&
    (2*q == 2*(9-(r : Int))-e-(r : Int)*(10-(r : Int))+ks K-2*t) &&
    !(r == 2 && e == 0 && q == 0) &&
    !(r == 2 && e == 1 && q == 0 && t == 0) &&
    (!(r == 2 && e == 0 && q == 1 && t == 1) || K == [2,4] || K == [3,3]) &&
    (!(r == 2 && e == 1 && q == 0 && t == 1) || K == [2,3])) = true
  rw [hleafB,decide_eq_true ht,hports,decide_eq_true hsum,hbal,htrapB,hCB,huB,hzB] <;> simp

#print axioms unmarked_B_profile
#print axioms marked_B_profile
#print axioms actual_localOK

/-- Specialize the already certified arithmetic interface to an actual prefix.
    The root batch proof is an explicit argument to avoid rebuilding the degree
    matrix in the geometry job; use rootBatch in the final Solution. -/
theorem actual_gap_from_batch (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p)
    (hb : ∀ r : Nat, 1 ≤ r → r ≤ 9 → batchOK r [] r 1 = true)
    (x : Fin 9 → Bool) (hx : x ∈ (CubeSubgraph.ofSnake hp (by decide)).Y) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    0 ≤ gap (G.yDeg x) (actualProfile G x) (G.eps1 x : Int)
      (G.rCount x : Int) (squareCount G x : Int) := by
  let G := CubeSubgraph.ofSnake hp (by decide)
  change 0 ≤ gap (G.yDeg x) (actualProfile G x) (G.eps1 x : Int)
      (G.rCount x : Int) (squareCount G x : Int)
  have hc : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hs : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp (by decide)
  have hr1 := complement_degree_pos G hc hs x hx
  have hd := G.sDeg_add_yDeg x
  have hr9 : G.yDeg x ≤ 9 := by omega
  have he := endpoint_mark_le_one p hp x
  change G.eps1 x ≤ 1 at he
  have he' : (G.eps1 x : Int) = 0 ∨ (G.eps1 x : Int) = 1 := by omega
  have hq := actual_q_range p hp x
  have hbal := actual_directional_balance G x hx
  have ht : 2*(squareCount G x : Int) =
      2*(9-(G.yDeg x : Int))-(G.eps1 x : Int)-
      (G.yDeg x : Int)*(10-(G.yDeg x : Int))+
      ks (actualProfile G x)-2*(G.rCount x : Int) := by omega
  exact gap_of_root_batch _ _ _ _ _ (hb _ hr1 hr9) (profile_length G x)
    (profile_sorted G hc hs x) he' hq (actual_localOK G hc hs x hx) ht

/- Named weights are definitionally identical to gap in Snake240Arithmetic.
   They give the remaining geometric proofs a stable, actual-vertex interface. -/
@[expose] noncomputable def actualA (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  flag (G.yDeg x == 2 && (G.eps1 x : Int) == 0 && (G.rCount x : Int) == 1 &&
    (squareCount G x : Int) == 0)
@[expose] noncomputable def actualU (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  flag (G.yDeg x == 2 && (G.eps1 x : Int) == 0 && (G.rCount x : Int) == 1 &&
    (squareCount G x : Int) == 1)
@[expose] noncomputable def actualZ (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  flag (G.yDeg x == 2 && (G.eps1 x : Int) == 1 && (G.rCount x : Int) == 0 &&
    (squareCount G x : Int) == 1)
@[expose] noncomputable def actualB33 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  actualU G x * flag (actualProfile G x == [3,3])
@[expose] noncomputable def actualG1 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  actualB33 G x - (if G.yDeg x ≥ 7 then min (squareCount G x : Int)
    (count (actualProfile G x) 3 / 2) else 0)
@[expose] noncomputable def actualG2 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  actualZ G x - (if G.yDeg x ≥ 8 then min (squareCount G x : Int)
    (min (count (actualProfile G x) 2) (2*count (actualProfile G x) 3)) else 0)
@[expose] noncomputable def actualG3 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  2*actualU G x + actualZ G x - (if G.yDeg x ≥ 7 then min (2*(squareCount G x : Int))
    (count (actualProfile G x) 2 + count (actualProfile G x) 3 +
      count (actualProfile G x) 4) else 0)
@[expose] noncomputable def actualG4 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  4*actualB33 G x + actualZ G x -
    (if G.yDeg x ≥ 7 then 2*count (actualProfile G x) 3 else 0)
@[expose] noncomputable def actualG5 (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  let K := actualProfile G x
  (actualU G x + actualZ G x)*flag (decide (count K 2 > 0)) -
    flag (G.yDeg x == 2 && (squareCount G x : Int) == 1 &&
      decide (count K 2 > 0) && K.any (fun k => decide (k ≥ 7)))
@[expose] noncomputable def actualClosure (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Int :=
  let r := G.yDeg x
  let q := (G.rCount x : Int)
  let m := if q == 0 then 9-(r : Int) else max 0 (8-(r : Int)-q)
  flag (r == 3 && (G.eps1 x : Int) == 0 && q == 0 && (squareCount G x : Int) == 0) -
    (if decide (r ≥ 4) && decide (r ≤ 6) then
      if m == 3 then 1 else if m == 4 then 2 else if m == 5 then 5 else 0 else 0)

theorem actual_A_sum (G : CubeSubgraph 9) (hc : G.S.card = 242)
    (hs : G.isSnake = true) : (∑ x ∈ G.Y, actualA G x) ≤ 2 := by
  have h := actual_A_card G hc hs
  have he : (∑ x ∈ G.Y, actualA G x) =
      ∑ x ∈ G.Y, if G.yDeg x = 2 ∧ G.eps1 x = 0 ∧ G.rCount x = 1 ∧
        squareCount G x = 0 then (1 : Int) else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [actualA,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
  rw [he,incidence_indicator]
  exact_mod_cast h

/-- Conditional final interface, NOT an unconditional no242 theorem.
    The six displayed structural sums must still be proved geometrically.
    The root batch argument is supplied by Snake240AllDegrees.rootBatch. -/
theorem no242_of_structural_sums (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p)
    (hb : ∀ r : Nat, 1 ≤ r → r ≤ 9 → batchOK r [] r 1 = true)
    (hstruct : let G := CubeSubgraph.ofSnake hp (by decide)
      (∑ x ∈ G.Y, actualG1 G x) ≤ 0 ∧
      (∑ x ∈ G.Y, actualG2 G x) ≤ 0 ∧
      (∑ x ∈ G.Y, actualG3 G x) ≤ 0 ∧
      (∑ x ∈ G.Y, actualG4 G x) ≤ 0 ∧
      (∑ x ∈ G.Y, actualG5 G x) ≤ 0 ∧
      (∑ x ∈ G.Y, actualClosure G x) ≤ 2) : False := by
  let G := CubeSubgraph.ofSnake hp (by decide)
  have hc : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hs : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp (by decide)
  obtain ⟨h1,h2,h3,h4,h5,hcl⟩ := hstruct
  obtain ⟨hy,hr,he,hq,hm⟩ := pooled_all_moments p hp
  let I (a b : Nat) (x : Fin 9 → Bool) :=
    cut (G.yDeg x) a b (actualProfile G x) (squareCount G x : Int)
  apply sum_dual G.Y (fun x => (G.yDeg x : Int)) (fun x => (G.eps1 x : Int))
    (fun x => (G.rCount x : Int))
    (fun x => ((G.yDeg x : Int)-2)*((G.yDeg x : Int)-3)-(squareCount G x : Int))
    (actualClosure G) (fun x => ((actualProfile G x).map (edge (G.yDeg x))).sum)
    (actualA G) (actualG1 G) (actualG2 G) (actualG3 G) (actualG4 G) (actualG5 G)
    (I 2 6) (I 3 2) (I 3 9) (I 7 5) (I 8 3)
    hy hr he hq hm hcl (actual_edge_cancel G) (actual_A_sum G hc hs)
    h1 h2 h3 h4 h5 (actual_interval_cut G 2 6) (actual_interval_cut G 3 2)
    (actual_interval_cut G 3 9) (actual_interval_cut G 7 5) (actual_interval_cut G 8 3)
  intro x hx
  have hg := actual_gap_from_batch p hp hb x hx
  change 0 ≤ gap (G.yDeg x) (actualProfile G x) (G.eps1 x : Int)
    (G.rCount x : Int) (squareCount G x : Int) at hg
  unfold gap at hg
  dsimp only at hg
  simpa only [actualA,actualU,actualZ,actualB33,actualG1,actualG2,actualG3,
    actualG4,actualG5,actualClosure,I,Int.ofNat_eq_coe] using (sub_nonneg.mp hg)

#print axioms actual_gap_from_batch
#print axioms actual_A_sum
#print axioms no242_of_structural_sums

/- S021: degree-two companion transport. -/
theorem degreeTwo_square_le_one (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 2) : squareCount G x ≤ 1 := by
  have h : 2 * squareCount G x ≤ 2 := by
    rw [← squarePorts_sum]
    calc
      _ ≤ ∑ _i ∈ exteriorDirs G x, (1 : Nat) := by
        apply Finset.sum_le_sum
        intro i hi
        have ho := squarePorts_overlap G x i hx (Finset.mem_filter.mp hi).2
        omega
      _ = 2 := by simp [exteriorDirs_card,hr]
  omega

/-- Any degree-two companion with a high neighbour has only one low
    exterior neighbour. In particular the owner can be recovered without
    choosing an orientation of the square. -/
theorem degreeTwo_low_neighbor_unique (G : CubeSubgraph 9)
    (c x y z : Fin 9 → Bool) (hc : G.yDeg c = 2)
    (hx : x ∈ G.Y) (hy : y ∈ G.Y) (hz : z ∈ G.Y)
    (hcx : Adj c x) (hcy : Adj c y) (hcz : Adj c z)
    (hx2 : G.yDeg x = 2) (hy2 : G.yDeg y = 2) (hz7 : 7 ≤ G.yDeg z) :
    x = y := by
  obtain ⟨a,ha⟩ := adj_iff_exists_flip.mp hcx
  obtain ⟨b,hb⟩ := adj_iff_exists_flip.mp hcz
  obtain ⟨i,hi⟩ := adj_iff_exists_flip.mp hcy
  subst x
  subst z
  subst y
  have hab : a ≠ b := by
    intro h
    rw [h] at hx2
    omega
  have hD := degreeTwo_dirs_eq G c hc a b hab hx hz
  have hm : i ∈ exteriorDirs G c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  rw [hD] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h
  · rw [h]
  · rw [h] at hy2
    omega

/-- Transport data for the degree-two companion cut. The high opposite
    certifies uniqueness of the low neighbour of the companion. -/
theorem B_degreeTwo_companion (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 2)
    (ht : squareCount G x = 1)
    (hB : (G.eps1 x = 0 ∧ G.rCount x = 1) ∨
      (G.eps1 x = 1 ∧ G.rCount x = 0))
    (h2 : 0 < count (actualProfile G x) 2) :
    ∃ c z : Fin 9 → Bool, c ∈ G.Y ∧ z ∈ G.Y ∧ Adj c x ∧ Adj c z ∧
      G.yDeg c = 2 ∧ 7 ≤ G.yDeg z ∧ squareCount G c = 1 := by
  classical
  have hgeom : ∃ a b : Fin 9, a ≠ b ∧ exteriorDirs G x = {a,b} ∧
      F (F x a) b ∈ G.Y ∧ 7 ≤ G.yDeg (F (F x a) b) := by
    rcases hB with ⟨he,hq⟩ | ⟨he,hq⟩
    · obtain ⟨a,b,hab,hD,hz,hhigh,_⟩ := unmarked_B_geometry G hcard x hx hr he hq ht
      exact ⟨a,b,hab,hD,hz,hhigh⟩
    · obtain ⟨a,b,hab,hD,hz,hhigh,_⟩ := marked_degreeTwo_geometry G hcard x hx hr he hq
      exact ⟨a,b,hab,hD,hz,by omega⟩
  obtain ⟨a,b,hab,hD,hz,hhigh⟩ := hgeom
  rw [profile_count_directional] at h2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 <
    ((exteriorDirs G x).filter (fun i => G.yDeg (F x i) = 2)).card by omega)
  have hi2 := (Finset.mem_filter.mp hi).2
  have hiD := (Finset.mem_filter.mp hi).1
  have hiy := (Finset.mem_filter.mp hiD).2
  have haY : F x a ∈ G.Y := by
    have hm : a ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  have hbY : F x b ∈ G.Y := by
    have hm : b ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  have hcommon : ∀ j k : Fin 9, j ≠ k → F x j ∈ G.Y → F x k ∈ G.Y →
      G.yDeg (F x j) = 2 → F (F x j) k ∈ G.Y →
      7 ≤ G.yDeg (F (F x j) k) →
      ∃ c z : Fin 9 → Bool, c ∈ G.Y ∧ z ∈ G.Y ∧ Adj c x ∧ Adj c z ∧
        G.yDeg c = 2 ∧ 7 ≤ G.yDeg z ∧ squareCount G c = 1 := by
    intro j k hjk hj hk hj2 hzk hz7
    let c := F x j
    let z := F c k
    have hback : F c j = x := flip_self _ _
    have hother : F (F c j) k = F x k := by rw [hback]
    have hpos : 0 < squareCount G c := (degreeTwo_corner_square G c hj2 j k hjk
      (by rw [hback]; exact hx) hzk).mpr (by rw [hother]; exact hk)
    have hcap := degreeTwo_square_le_one G c hj hj2
    exact ⟨c,z,hj,hzk,adj_symm.mpr (adj_flip _ _),adj_flip _ _,hj2,hz7,by omega⟩
  rw [hD] at hiD
  simp only [Finset.mem_insert,Finset.mem_singleton] at hiD
  rcases hiD with h | h
  · rw [h] at hi2
    exact hcommon a b hab haY hbY hi2 hz hhigh
  · rw [h] at hi2
    exact hcommon b a hab.symm hbY haY hi2 (by rw [flip_comm]; exact hz)
      (by rw [flip_comm]; exact hhigh)

set_option maxHeartbeats 8000000 in
theorem actualG5_sum (G : CubeSubgraph 9) (hcard : G.S.card = 242) :
    (∑ x ∈ G.Y, actualG5 G x) ≤ 0 := by
  classical
  let P (x : Fin 9 → Bool) : Prop := G.yDeg x = 2 ∧ squareCount G x = 1 ∧
    ((G.eps1 x = 0 ∧ G.rCount x = 1) ∨ (G.eps1 x = 1 ∧ G.rCount x = 0)) ∧
    0 < count (actualProfile G x) 2
  let Q (x : Fin 9 → Bool) : Prop := G.yDeg x = 2 ∧ squareCount G x = 1 ∧
    0 < count (actualProfile G x) 2 ∧ (actualProfile G x).any (fun k => decide (k ≥ 7)) = true
  let A := G.Y.filter P
  let B := G.Y.filter Q
  have hdata : ∀ x ∈ A, ∃ c z : Fin 9 → Bool, c ∈ G.Y ∧ z ∈ G.Y ∧
      Adj c x ∧ Adj c z ∧ G.yDeg c = 2 ∧ 7 ≤ G.yDeg z ∧ squareCount G c = 1 := by
    intro x hx
    have hh := Finset.mem_filter.mp hx
    exact B_degreeTwo_companion G hcard x hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  let f (x : Fin 9 → Bool) := if h : x ∈ A then Classical.choose (hdata x h) else x
  have hspec : ∀ x ∈ A, ∃ z : Fin 9 → Bool, f x ∈ G.Y ∧ z ∈ G.Y ∧
      Adj (f x) x ∧ Adj (f x) z ∧ G.yDeg (f x) = 2 ∧
      7 ≤ G.yDeg z ∧ squareCount G (f x) = 1 := by
    intro x hx
    simpa only [f,dif_pos hx] using Classical.choose_spec (hdata x hx)
  have hmaps : Set.MapsTo f ↑A ↑B := by
    intro x hx
    obtain ⟨z,hc,hz,hcx,hcz,hc2,hz7,hct⟩ := hspec x hx
    have hh := Finset.mem_filter.mp hx
    have hx2 : G.yDeg x = 2 := hh.2.1
    have hmem : x ∈ exteriorNbrs G (f x) := Finset.mem_filter.mpr ⟨hh.1,hcx⟩
    have hcount : 0 < count (actualProfile G (f x)) 2 := by
      rw [profile_count_card]
      have hmem' : x ∈ (exteriorNbrs G (f x)).filter (fun y => G.yDeg y = 2) :=
        Finset.mem_filter.mpr ⟨hmem,hx2⟩
      have hpos := Finset.card_pos.mpr ⟨x,hmem'⟩
      omega
    have hzmem : G.yDeg z ∈ actualProfile G (f x) :=
      (profile_mem G (f x) _).mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hcz⟩,rfl⟩
    have hany : (actualProfile G (f x)).any (fun k => decide (k ≥ 7)) = true :=
      List.any_eq_true.mpr ⟨G.yDeg z,hzmem,decide_eq_true hz7⟩
    exact Finset.mem_filter.mpr ⟨hc,hc2,hct,hcount,hany⟩
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy heq
    obtain ⟨z,hc,hz,hcx,hcz,hc2,hz7,hct⟩ := hspec x hx
    obtain ⟨w,_,hw,hdy,hdw,hd2,hw7,hdt⟩ := hspec y hy
    have hhx := Finset.mem_filter.mp hx
    have hhy := Finset.mem_filter.mp hy
    rw [← heq] at hdy
    exact degreeTwo_low_neighbor_unique G (f x) x y z hc2 hhx.1 hhy.1 hz hcx hdy hcz
      hhx.2.1 hhy.2.1 hz7
  have hcardAB := Finset.card_le_card_of_injOn f hmaps hinj
  have hpoint : ∀ x ∈ G.Y, actualG5 G x =
      (if P x then (1 : Int) else 0) - (if Q x then (1 : Int) else 0) := by
    intro x hx
    let U : Prop := G.yDeg x = 2 ∧ G.eps1 x = 0 ∧ G.rCount x = 1 ∧ squareCount G x = 1
    let Z : Prop := G.yDeg x = 2 ∧ G.eps1 x = 1 ∧ G.rCount x = 0 ∧ squareCount G x = 1
    have hU : actualU G x = (if U then (1 : Int) else 0) := by
      simp [actualU,U,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
    have hZ : actualZ G x = (if Z then (1 : Int) else 0) := by
      simp [actualZ,Z,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
    have hQ : flag (G.yDeg x == 2 && (squareCount G x : Int) == 1 &&
        decide (count (actualProfile G x) 2 > 0) &&
        (actualProfile G x).any (fun k => decide (k ≥ 7))) =
          (if Q x then (1 : Int) else 0) := by
      simp [Q,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
    have hP : P x ↔ (U ∨ Z) ∧ 0 < count (actualProfile G x) 2 := by
      constructor
      · rintro ⟨hr,ht,hcases,hn⟩
        rcases hcases with ⟨he,hq⟩ | ⟨he,hq⟩
        · exact ⟨Or.inl ⟨hr,he,hq,ht⟩,hn⟩
        · exact ⟨Or.inr ⟨hr,he,hq,ht⟩,hn⟩
      · rintro ⟨hu | hz,hn⟩
        · exact ⟨hu.1,hu.2.2.2,Or.inl ⟨hu.2.1,hu.2.2.1⟩,hn⟩
        · exact ⟨hz.1,hz.2.2.2,Or.inr ⟨hz.2.1,hz.2.2.1⟩,hn⟩
    have hdis : ¬(U ∧ Z) := by
      intro hh
      dsimp [U,Z] at hh
      omega
    change (actualU G x + actualZ G x) * flag (decide (count (actualProfile G x) 2 > 0)) -
      flag (G.yDeg x == 2 && (squareCount G x : Int) == 1 &&
        decide (count (actualProfile G x) 2 > 0) &&
        (actualProfile G x).any (fun k => decide (k ≥ 7))) = _
    rw [hU,hZ,hQ]
    simp only [hP]
    by_cases hu : U
    · have hz : ¬Z := fun hz => hdis ⟨hu,hz⟩
      by_cases hn : 0 < count (actualProfile G x) 2 <;> simp [hu,hz,hn,flag]
    · by_cases hz : Z <;> by_cases hn : 0 < count (actualProfile G x) 2 <;>
        simp [hu,hz,hn,flag]
  rw [Finset.sum_congr rfl hpoint,Finset.sum_sub_distrib,incidence_indicator,incidence_indicator]
  change (A.card : Int) - (B.card : Int) ≤ 0
  omega

#print axioms degreeTwo_square_le_one
#print axioms degreeTwo_low_neighbor_unique
#print axioms B_degreeTwo_companion
#print axioms actualG5_sum

/- S021: owner separation without assuming any disjointness of marked pairs. -/
theorem snake_dir_of_not_exterior (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (i : Fin 9) (hi : i ∉ exteriorDirs G x) : F x i ∈ G.S := by
  by_contra h
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.mem_Y.mpr h⟩)

theorem three_snake_neighbors_exterior (G : CubeSubgraph 9)
    (v : Fin 9 → Bool) (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : F v a ∈ G.S) (hb : F v b ∈ G.S) (hc : F v c ∈ G.S) : v ∈ G.Y := by
  apply G.mem_Y.mpr
  intro hv
  have hs : ({a,b,c} : Finset (Fin 9)) ⊆ snakeDirs G v := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  have h := Finset.card_le_card hs
  rw [snakeDirs_card,G.sDeg_of_mem_S hv] at h
  have h3 : ({a,b,c} : Finset (Fin 9)).card = 3 := by
    simp [hab,hac,hbc]
  rw [h3] at h
  split at h <;> omega

theorem unmarked_base_internal (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (he : G.eps1 x = 0) (i : Fin 9) (hi : F x i ∈ G.S) :
    (snakeDirs G (F x i)).card = 2 := by
  have hE : F x i ∉ G.E0 := by
    intro h
    have hm : i ∈ Finset.univ.filter (fun j : Fin 9 => F x j ∈ G.E0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hp := Finset.card_pos.mpr ⟨i,hm⟩
    change 0 < G.eps1 x at hp
    omega
  rw [snakeDirs_card,G.sDeg_of_mem_S hi]
  simp [hE]

/-- S009 shared-base contradiction, in coordinates relative to the first
    owner. In fact q=1 is unnecessary: an internal common base has a
    second S-neighbour outside the three displayed directions, and that
    neighbour would have three S-neighbours. No marked-marked separation. -/
theorem unmarked_shared_owner_impossible (G : CubeSubgraph 9)
    (x : Fin 9 → Bool) (a b j : Fin 9)
    (hab : a ≠ b) (haj : a ≠ j) (hbj : b ≠ j)
    (hx : x ∈ G.Y) (he : G.eps1 x = 0)
    (hD : exteriorDirs G x = {a,b})
    (hx' : F (F x j) b ∈ G.Y)
    (hD' : exteriorDirs G (F (F x j) b) = {a,j}) : False := by
  classical
  let v := F x j
  let x' := F v b
  have hvS : v ∈ G.S := snake_dir_of_not_exterior G x j (by rw [hD]; simp [haj.symm,hbj.symm])
  have hvcard : (snakeDirs G v).card = 2 := unmarked_base_internal G x he j hvS
  have hjY : F v j ∈ G.Y := by rw [show F v j = x from flip_self x j]; exact hx
  have hbY : F v b ∈ G.Y := hx'
  have hget : ∃ k ∈ snakeDirs G v, k ≠ a := by
    by_contra hn
    have hsub : snakeDirs G v ⊆ {a} := by
      intro k hk
      apply Finset.mem_singleton.mpr
      by_contra hka
      exact hn ⟨k,hk,hka⟩
    have hh := Finset.card_le_card hsub
    rw [hvcard,Finset.card_singleton] at hh
    omega
  obtain ⟨k,hk,hka⟩ := hget
  have hwS : F v k ∈ G.S := (Finset.mem_filter.mp hk).2
  have hkj : k ≠ j := by
    intro h
    rw [h] at hwS
    exact G.mem_Y.mp hjY hwS
  have hkb : k ≠ b := by
    intro h
    rw [h] at hwS
    exact G.mem_Y.mp hbY hwS
  have hxk : F x k ∈ G.S := snake_dir_of_not_exterior G x k (by rw [hD]; simp [hka,hkb])
  have hx'k : F x' k ∈ G.S := snake_dir_of_not_exterior G x' k (by rw [show exteriorDirs G x' = {a,j} from hD']; simp [hka,hkj])
  let w := F v k
  have hwk : F w k ∈ G.S := by rw [show F w k = v from flip_self v k]; exact hvS
  have hwj : F w j ∈ G.S := by
    change F (F v k) j ∈ G.S
    rw [flip_comm v k j,show F v j = x from flip_self x j]
    exact hxk
  have hwb : F w b ∈ G.S := by
    change F (F v k) b ∈ G.S
    rw [flip_comm v k b]
    exact hx'k
  exact G.mem_Y.mp (three_snake_neighbors_exterior G w k j b hkj hkb hbj.symm hwk hwj hwb) hwS

/-- The opposite of a pure three-face lies in Y and its three back
    directions are S directions. This uses only the missing square count. -/
theorem pure_threeFace_target (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : exteriorDirs G x = {a,b,c}) (ht : squareCount G x = 0) :
    let y := F (F (F x a) b) c
    y ∈ G.Y ∧ ({a,b,c} : Finset (Fin 9)) ⊆ snakeDirs G y := by
  classical
  have hY : ∀ i ∈ ({a,b,c} : Finset (Fin 9)), F x i ∈ G.Y := by
    intro i hi
    rw [← hD] at hi
    exact (Finset.mem_filter.mp hi).2
  have hp : ∀ i j : Fin 9, i ≠ j → i ∈ ({a,b,c} : Finset (Fin 9)) →
      j ∈ ({a,b,c} : Finset (Fin 9)) → F (F x i) j ∈ G.S := by
    intro i j hij hi hj
    by_contra h
    have hm : (i,j) ∈ emptyPairs G x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hij,hY i hi,hY j hj,G.mem_Y.mpr h⟩
    have hpos := Finset.card_pos.mpr ⟨(i,j),hm⟩
    have htwo := two_mul_squareCount G x
    omega
  let y := F (F (F x a) b) c
  have ha : F y a ∈ G.S := by
    change F (F (F (F x a) b) c) a ∈ G.S
    rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self]
    exact hp b c hbc (by simp) (by simp)
  have hb : F y b ∈ G.S := by
    change F (F (F (F x a) b) c) b ∈ G.S
    rw [flip_comm (F (F x a) b) c b,flip_self]
    exact hp a c hac (by simp) (by simp)
  have hc : F y c ∈ G.S := by
    change F (F (F (F x a) b) c) c ∈ G.S
    rw [flip_self]
    exact hp a b hab (by simp) (by simp)
  refine ⟨three_snake_neighbors_exterior G y a b c hab hac hbc ha hb hc,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩

/-- Available isolated ports satisfy the actual closure budget's m.
    Use the already proved path-index injection, not an unproved forest. -/
theorem isolated_direction_cap (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    ((snakeDirs G x \ activeDirs G x).card : Int) ≤
      if (G.rCount x : Int) == 0 then 9-(G.yDeg x : Int)
      else max 0 (8-(G.yDeg x : Int)-(G.rCount x : Int)) := by
  let G := CubeSubgraph.ofSnake hp (by decide)
  change ((snakeDirs G x \ activeDirs G x).card : Int) ≤
    if (G.rCount x : Int) == 0 then 9-(G.yDeg x : Int)
    else max 0 (8-(G.yDeg x : Int)-(G.rCount x : Int))
  have hsub := activeDirs_subset G x
  rw [Finset.card_sdiff_of_subset hsub,snakeDirs_card]
  have hcard := Finset.card_le_card hsub
  rw [snakeDirs_card] at hcard
  have hd := G.sDeg_add_yDeg x
  by_cases hq : G.rCount x = 0
  · simp [hq]
    omega
  · have hpos : 0 < G.rCount x := Nat.pos_of_ne_zero hq
    have h := active_direction_cap p hp x
    change 0 < G.rCount x → G.rCount x + 1 ≤ (activeDirs G x).card at h
    specialize h hpos
    have hq' : (G.rCount x : Int) ≠ 0 := by exact_mod_cast hq
    simp only [beq_iff_eq,hq',if_false]
    omega

#print axioms three_snake_neighbors_exterior
#print axioms unmarked_shared_owner_impossible
#print axioms pure_threeFace_target
#print axioms isolated_direction_cap

/- S021: unique corner, fibre transport, and three-face isolation. -/
theorem degreeTwo_opposite_eq (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 2) (a b : Fin 9) (hab : a ≠ b)
    (hD : exteriorDirs G x = {a,b}) :
    G.yn2Corner (by decide) x = F (F x a) b := by
  have hd := G.sDeg_add_yDeg x
  have hxm : x ∈ G.Ym (9-2) := Finset.mem_filter.mpr ⟨hx,by omega⟩
  simp only [CubeSubgraph.yn2Corner,hxm,↓reduceDIte]
  set i := Classical.choose (G.yn2_exists_pair (by decide : 2 ≤ 9) hxm)
  set j := Classical.choose (Classical.choose_spec (G.yn2_exists_pair (by decide : 2 ≤ 9) hxm))
  have h := Classical.choose_spec (Classical.choose_spec (G.yn2_exists_pair (by decide : 2 ≤ 9) hxm))
  have hi : i ∈ exteriorDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1⟩
  have hj : j ∈ exteriorDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2.1⟩
  have hij : i ≠ j := h.1
  change F (F x i) j = F (F x a) b
  rw [hD] at hi hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · exact (hij (h1.trans h2.symm)).elim
  · rw [h1,h2]
  · rw [h1,h2,flip_comm]
  · exact (hij (h1.trans h2.symm)).elim

/-- The two owner directions are the same two directions at its opposite,
    with the companion labels interchanged. In particular the opposite
    fibre embeds into its unordered all-Y squares. -/
theorem owner_pair_at_opposite (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hx : x ∈ G.Y) (hr : G.yDeg x = 2) (ht : squareCount G x = 1)
    (a b : Fin 9) (hab : a ≠ b) (hD : exteriorDirs G x = {a,b}) :
    let c := G.yn2Corner (by decide) x
    c ∈ G.Y ∧ x = F (F c a) b ∧
      (a,b) ∈ emptyPairs G c ∧ (b,a) ∈ emptyPairs G c := by
  let c := G.yn2Corner (by decide) x
  have hceq : c = F (F x a) b := degreeTwo_opposite_eq G x hx hr a b hab hD
  have ha : F x a ∈ G.Y := by
    have hm : a ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  have hb : F x b ∈ G.Y := by
    have hm : b ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  have hc : c ∈ G.Y := by
    rw [hceq]
    exact (degreeTwo_corner_square G x hr a b hab ha hb).mp (by omega)
  have hca : F c a = F x b := by rw [hceq,flip_comm (F x a) b a,flip_self]
  have hcb : F c b = F x a := by rw [hceq,flip_self]
  have hback : F (F c a) b = x := by rw [hca,flip_self]
  have hback' : F (F c b) a = x := by rw [hcb,flip_self]
  refine ⟨hc,hback.symm,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,by rw [hca]; exact hb,by rw [hcb]; exact ha,by rw [hback]; exact hx⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.symm,by rw [hcb]; exact ha,by rw [hca]; exact hb,by rw [hback']; exact hx⟩

/-- A canonical ordered-pair presentation of any degree-two owner
    containing a specified port. -/
theorem degreeTwo_pair_through (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hr : G.yDeg x = 2) (a : Fin 9) (ha : a ∈ exteriorDirs G x) :
    ∃ b : Fin 9, a ≠ b ∧ exteriorDirs G x = {a,b} := by
  have hc : (exteriorDirs G x).card = 2 := (exteriorDirs_card G x).trans hr
  obtain ⟨i,j,hij,hD⟩ := Finset.card_eq_two.mp hc
  rw [hD] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨j,hij,hD⟩
  · exact ⟨i,hij.symm,by rw [hD]; ext k; simp [or_comm]⟩

/-- Actual common-opposite port separation for unmarked B owners.
    Only the first owner is required to be unmarked. -/
theorem common_opposite_unmarked_disjoint (G : CubeSubgraph 9)
    (x z : Fin 9 → Bool) (hx : x ∈ G.Y) (hz : z ∈ G.Y)
    (hr : G.yDeg x = 2) (hrz : G.yDeg z = 2)
    (ht : squareCount G x = 1) (htz : squareCount G z = 1)
    (he : G.eps1 x = 0) (hne : x ≠ z)
    (hopp : G.yn2Corner (by decide) x = G.yn2Corner (by decide) z) :
    Disjoint (exteriorDirs G x) (exteriorDirs G z) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hax haz
  obtain ⟨b,hab,hD⟩ := degreeTwo_pair_through G x hr a hax
  obtain ⟨j,haj,hD'⟩ := degreeTwo_pair_through G z hrz a haz
  let c := G.yn2Corner (by decide) x
  have hxback : x = F (F c a) b := (owner_pair_at_opposite G x hx hr ht a b hab hD).2.1
  have hzback : z = F (F c a) j := by
    rw [show c = G.yn2Corner (by decide) z from hopp]
    exact (owner_pair_at_opposite G z hz hrz htz a j haj hD').2.1
  have hbj : b ≠ j := by
    intro hh
    apply hne
    rw [hxback,hzback,hh]
  have hzrel : F (F x j) b = z := by
    rw [hxback,flip_comm (F c a) b j,flip_self]
    exact hzback.symm
  exact unmarked_shared_owner_impossible G x a b j hab haj hbj hx he hD
    (hzrel.symm ▸ hz) (hzrel.symm ▸ hD')

/-- Count the fibres of any total transport into a finite target.
    This is the global summation primitive for owner and pure-source cuts. -/
theorem finite_transport_card {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β)
    (hmap : ∀ a ∈ A, f a ∈ B) :
    (∑ b ∈ B, ((A.filter (fun a => f a = b)).card : Int)) = A.card := by
  classical
  simp_rw [← incidence_indicator]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _a ∈ A, (1 : Int) := by
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = (if f a = f a then (1 : Int) else 0) := by
          apply Finset.sum_eq_single (f a)
          · intro b hb hn
            simp [Ne.symm hn]
          · intro hn
            exact (hn (hmap a ha)).elim
        _ = 1 := by simp
    _ = _ := by simp

theorem finite_transport_capacity {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β) (cap : β → Int)
    (hmap : ∀ a ∈ A, f a ∈ B)
    (hcap : ∀ b ∈ B, ((A.filter (fun a => f a = b)).card : Int) ≤ cap b) :
    (A.card : Int) ≤ ∑ b ∈ B, cap b := by
  rw [← finite_transport_card A B f hmap]
  exact Finset.sum_le_sum hcap

/-- Outside the three pure-source directions, a hit in the diagonal
    layer forces the target-column vertex into Y. The one-missing-lateral
    rule excludes both lateral neighbours being exterior; the three-S
    degree constraint then excludes the target-column S neighbour. -/
theorem pure_diagonal_hit_forces_exterior (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 3)
    (he : G.eps1 x = 0) (hq : G.rCount x = 0) (ht : squareCount G x = 0)
    (a b c j : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hD : exteriorDirs G x = {a,b,c})
    (hHit : F (F (F x b) c) j ∈ G.S) :
    F (F (F (F x a) b) c) j ∈ G.Y := by
  classical
  let v := F x j
  let w := F (F v b) c
  let y := F (F (F x a) b) c
  have hvS : v ∈ G.S := snake_dir_of_not_exterior G x j (by rw [hD]; simp [hja,hjb,hjc])
  have hj : j ∈ snakeDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvS⟩
  have hlat := pure_base_laterals G x hx hr he hq j hj
  have hlat' : (({a,b,c} : Finset (Fin 9)).filter (fun i => F v i ∈ G.Y)).card = 1 := by
    rw [← hD]
    exact hlat
  have hOne : F v b ∈ G.S ∨ F v c ∈ G.S := by
    by_contra hn
    have hbY : F v b ∈ G.Y := G.mem_Y.mpr (fun h => hn (Or.inl h))
    have hcY : F v c ∈ G.Y := G.mem_Y.mpr (fun h => hn (Or.inr h))
    have hsub : ({b,c} : Finset (Fin 9)) ⊆ ({a,b,c} : Finset (Fin 9)).filter (fun i => F v i ∈ G.Y) := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simp,hbY⟩
      · exact Finset.mem_filter.mpr ⟨by simp,hcY⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hbc,hlat'] at h
    omega
  have hwS : w ∈ G.S := by
    change F (F (F x j) b) c ∈ G.S
    rw [flip_comm x j b,flip_comm (F x b) j c]
    exact hHit
  have htarget := (pure_threeFace_target G x a b c hab hac hbc hD ht).2
  have hda : F y a ∈ G.S := (Finset.mem_filter.mp (htarget (by simp : a ∈ ({a,b,c} : Finset (Fin 9))))).2
  have hwj : F w j ∈ G.S := by
    change F (F (F (F x j) b) c) j ∈ G.S
    rw [flip_comm (F (F x j) b) c j,flip_comm (F x j) b j,flip_self]
    have heq : F y a = F (F x b) c := by
      change F (F (F (F x a) b) c) a = _
      rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self]
    rwa [heq] at hda
  have hwa : F w a = F y j := by
    change F (F (F (F x j) b) c) a = F (F (F (F x a) b) c) j
    rw [flip_comm (F (F x j) b) c a,flip_comm (F x j) b a,flip_comm x j a,
      flip_comm (F x a) j b,flip_comm (F (F x a) b) j c]
  apply G.mem_Y.mpr
  intro hyS
  have hwaS : F w a ∈ G.S := by rw [hwa]; exact hyS
  rcases hOne with hbs | hcs
  · have hwc : F w c ∈ G.S := by change F (F (F v b) c) c ∈ G.S; rw [flip_self]; exact hbs
    exact G.mem_Y.mp (three_snake_neighbors_exterior G w j a c hja hjc hac hwj hwaS hwc) hwS
  · have hwb : F w b ∈ G.S := by change F (F (F v b) c) b ∈ G.S; rw [flip_comm (F v b) c b,flip_self]; exact hcs
    exact G.mem_Y.mp (three_snake_neighbors_exterior G w j a b hja hjb hab hwj hwaS hwb) hwS

#print axioms degreeTwo_opposite_eq
#print axioms owner_pair_at_opposite
#print axioms common_opposite_unmarked_disjoint
#print axioms finite_transport_capacity
#print axioms pure_diagonal_hit_forces_exterior

/- S021: owner incidence rows, including marked-port multiplicity. -/
def OwnerAt (G : CubeSubgraph 9) (c x : Fin 9 → Bool) : Prop :=
  x ∈ G.Y ∧ G.yDeg x = 2 ∧ squareCount G x = 1 ∧
    G.yn2Corner (by decide) x = c

theorem owner_port_spec (G : CubeSubgraph 9) (c x : Fin 9 → Bool)
    (ho : OwnerAt G c x) (i : Fin 9) (hi : i ∈ exteriorDirs G x) :
    F c i ∈ G.Y ∧ Adj (F c i) x ∧ G.yDeg (F c i) ∈ actualProfile G x := by
  obtain ⟨j,hij,hD⟩ := degreeTwo_pair_through G x ho.2.1 i hi
  have hceq : c = F (F x i) j :=
    ho.2.2.2.symm.trans (degreeTwo_opposite_eq G x ho.1 ho.2.1 i j hij hD)
  have hj : j ∈ exteriorDirs G x := by rw [hD]; simp
  have hji : F c i = F x j := by rw [hceq,flip_comm (F x i) j i,flip_self]
  rw [hji]
  exact ⟨(Finset.mem_filter.mp hj).2,adj_symm.mpr (adj_flip _ _),
    (profile_mem_direction G x _).mpr ⟨j,hj,rfl⟩⟩

theorem owner_port_count (G : CubeSubgraph 9) (c x : Fin 9 → Bool)
    (ho : OwnerAt G c x) (k : Nat) :
    (((exteriorDirs G x).filter (fun i => G.yDeg (F c i) = k)).card : Int) =
      count (actualProfile G x) k := by
  classical
  obtain ⟨a,b,hab,hD⟩ := Finset.card_eq_two.mp
    ((exteriorDirs_card G x).trans ho.2.1)
  have hceq : c = F (F x a) b :=
    ho.2.2.2.symm.trans (degreeTwo_opposite_eq G x ho.1 ho.2.1 a b hab hD)
  have hca : F c a = F x b := by rw [hceq,flip_comm (F x a) b a,flip_self]
  have hcb : F c b = F x a := by rw [hceq,flip_self]
  rw [profile_count_directional,hD]
  by_cases ha : G.yDeg (F x a) = k <;> by_cases hb : G.yDeg (F x b) = k <;>
    simp [Finset.filter_insert,Finset.filter_singleton,hca,hcb,ha,hb,hab,Ne.symm hab]

/-- Each owner has two distinct ordered square presentations at the high
    opposite, and an ordered square presentation determines its owner. -/
theorem owner_square_fibre_cap (G : CubeSubgraph 9) (c : Fin 9 → Bool)
    (O : Finset (Fin 9 → Bool)) (ho : ∀ x ∈ O, OwnerAt G c x) :
    (O.card : Int) ≤ (squareCount G c : Int) := by
  classical
  let f (p : Fin 9 × Fin 9) := F (F c p.1) p.2
  let A := (emptyPairs G c).filter (fun p => f p ∈ O)
  have hm : ∀ p ∈ A, f p ∈ O := fun p hp => (Finset.mem_filter.mp hp).2
  have hsum := finite_transport_card A O f hm
  have hf : ∀ x ∈ O, (2 : Int) ≤ ((A.filter (fun p => f p = x)).card : Int) := by
    intro x hx
    have h := ho x hx
    obtain ⟨a,b,hab,hD⟩ := Finset.card_eq_two.mp ((exteriorDirs_card G x).trans h.2.1)
    have hh := owner_pair_at_opposite G x h.1 h.2.1 h.2.2.1 a b hab hD
    change G.yn2Corner (by decide) x ∈ G.Y ∧
      x = F (F (G.yn2Corner (by decide) x) a) b ∧
      (a,b) ∈ emptyPairs G (G.yn2Corner (by decide) x) ∧
      (b,a) ∈ emptyPairs G (G.yn2Corner (by decide) x) at hh
    rw [h.2.2.2] at hh
    have hf1 : f (a,b) = x := hh.2.1.symm
    have hf2 : f (b,a) = x := by change F (F c b) a = x; rw [flip_comm]; exact hf1
    have hsub : ({(a,b),(b,a)} : Finset (Fin 9 × Fin 9)) ⊆ A.filter (fun p => f p = x) := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh.2.2.1,hf1.symm ▸ hx⟩,hf1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh.2.2.2,hf2.symm ▸ hx⟩,hf2⟩
    have hne : (a,b) ≠ (b,a) := fun h => hab (congrArg Prod.fst h)
    have hh' := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hh'
    exact_mod_cast hh'
  have h := Finset.sum_le_sum hf
  rw [hsum] at h
  simp [nsmul_eq_mul] at h
  have hA := Finset.card_le_card (Finset.filter_subset (fun p => f p ∈ O) (emptyPairs G c))
  change A.card ≤ (emptyPairs G c).card at hA
  have ht := two_mul_squareCount G c
  omega

theorem owner_port_mass_sum {α β : Type*} [DecidableEq β]
    (A : Finset α) (D : Finset β) (ports : α → Finset β) :
    (∑ i ∈ D, ((A.filter (fun x => i ∈ ports x)).card : Int)) =
      ∑ x ∈ A, ((D.filter (fun i => i ∈ ports x)).card : Int) := by
  classical
  simp_rw [← incidence_indicator]
  exact Finset.sum_comm

set_option maxHeartbeats 2000000 in
/-- All four local owner-packing inequalities at once. U are unmarked
    owners, Z marked owners and B the unmarked 33 subfamily. The hypotheses
    describe actual degree-two owner fibres and their proved profiles, not
    any assumption of the desired cuts. -/
theorem owner_local_pack (G : CubeSubgraph 9) (c : Fin 9 → Bool)
    (hc : c ∈ G.Y) (hhigh : 7 ≤ G.yDeg c)
    (U Z B : Finset (Fin 9 → Bool))
    (hUZ : Disjoint U Z) (hBU : B ⊆ U)
    (ho : ∀ x ∈ U ∪ Z, OwnerAt G c x)
    (hu : ∀ x ∈ U, G.eps1 x = 0 ∧
      (actualProfile G x = [2,4] ∨ actualProfile G x = [3,3]))
    (hz : ∀ x ∈ Z, actualProfile G x = [2,3])
    (hb : ∀ x ∈ B, actualProfile G x = [3,3]) :
    let n2 := count (actualProfile G c) 2
    let n3 := count (actualProfile G c) 3
    let n4 := count (actualProfile G c) 4
    let t := (squareCount G c : Int)
    (B.card : Int) ≤ min t (n3/2) ∧
      (Z.card : Int) ≤ min t (min n2 (2*n3)) ∧
      2*(U.card : Int)+(Z.card : Int) ≤ min (2*t) (n2+n3+n4) ∧
      4*(B.card : Int)+(Z.card : Int) ≤ 2*n3 := by
  classical
  let D := exteriorDirs G c
  let D2 := D.filter (fun i => G.yDeg (F c i) = 2)
  let D3 := D.filter (fun i => G.yDeg (F c i) = 3)
  let D4 := D.filter (fun i => G.yDeg (F c i) = 4)
  let D234 := (D2 ∪ D3) ∪ D4
  let u (i : Fin 9) := ((U.filter (fun x => i ∈ exteriorDirs G x)).card : Int)
  let z (i : Fin 9) := ((Z.filter (fun x => i ∈ exteriorDirs G x)).card : Int)
  let b (i : Fin 9) := ((B.filter (fun x => i ∈ exteriorDirs G x)).card : Int)
  have hU : ∀ x ∈ U, OwnerAt G c x := fun x hx => ho x (Finset.mem_union_left _ hx)
  have hZ : ∀ x ∈ Z, OwnerAt G c x := fun x hx => ho x (Finset.mem_union_right _ hx)
  have hB : ∀ x ∈ B, OwnerAt G c x := fun x hx => hU x (hBU hx)
  have hD2 : (D2.card : Int) = count (actualProfile G c) 2 := (profile_count_directional G c 2).symm
  have hD3 : (D3.card : Int) = count (actualProfile G c) 3 := (profile_count_directional G c 3).symm
  have hD4 : (D4.card : Int) = count (actualProfile G c) 4 := (profile_count_directional G c 4).symm
  have hD234 : (D234.card : Int) ≤ (D2.card : Int)+(D3.card : Int)+(D4.card : Int) := by
    have h1 := Finset.card_union_le D2 D3
    have h2 := Finset.card_union_le (D2 ∪ D3) D4
    change D234.card ≤ _ at h2
    omega
  have hSep : ∀ x ∈ U, ∀ y ∈ U ∪ Z, x ≠ y →
      Disjoint (exteriorDirs G x) (exteriorDirs G y) := by
    intro x hx y hy hne
    have hx' := hU x hx
    have hy' := ho y hy
    exact common_opposite_unmarked_disjoint G x y hx'.1 hy'.1 hx'.2.1 hy'.2.1
      hx'.2.2.1 hy'.2.2.1 (hu x hx).1 hne (hx'.2.2.2.trans hy'.2.2.2.symm)
  have huRow : ∀ i, u i ≤ 1 := by
    intro i
    have hh : (U.filter (fun x => i ∈ exteriorDirs G x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      by_contra hne
      exact (Finset.disjoint_left.mp (hSep x hx'.1 y (Finset.mem_union_left _ hy'.1) hne))
        hx'.2 hy'.2
    dsimp [u]
    exact_mod_cast hh
  have hbRow : ∀ i, b i ≤ u i := by
    intro i
    have hh : B.filter (fun x => i ∈ exteriorDirs G x) ⊆
        U.filter (fun x => i ∈ exteriorDirs G x) := by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hBU hh.1,hh.2⟩
    dsimp [b,u]
    exact_mod_cast Finset.card_le_card hh
  have hSepRow : ∀ i, 0 < u i → z i = 0 := by
    intro i hi
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (U.filter (fun x => i ∈ exteriorDirs G x)).card by
      change 0 < ((U.filter (fun x => i ∈ exteriorDirs G x)).card : Int) at hi
      omega)
    have hx' := Finset.mem_filter.mp hx
    have hzero : (Z.filter (fun y => i ∈ exteriorDirs G y)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hne : x ≠ y := fun h => (Finset.disjoint_left.mp hUZ) hx'.1 (h.symm ▸ hy'.1)
      exact (Finset.disjoint_left.mp (hSep x hx'.1 y (Finset.mem_union_right _ hy'.1) hne))
        hx'.2 hy'.2
    simp [z,hzero]
  have hzRow2 : ∀ i ∈ D2, z i ≤ 1 := by
    intro i hi
    have hi2 : G.yDeg (F c i) = 2 := (Finset.mem_filter.mp hi).2
    have h : (Z.filter (fun x => i ∈ exteriorDirs G x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have ox := hZ x hx'.1
      have oy := hZ y hy'.1
      have sx := owner_port_spec G c x ox i hx'.2
      have sy := owner_port_spec G c y oy i hy'.2
      exact degreeTwo_low_neighbor_unique G (F c i) x y c hi2 ox.1 oy.1 hc
        sx.2.1 sy.2.1 (adj_symm.mpr (adj_flip _ _)) ox.2.1 oy.2.1 hhigh
    dsimp [z]
    exact_mod_cast h
  have hzRow3 : ∀ i ∈ D3, z i ≤ 2 := by
    intro i hi
    have hi3 : G.yDeg (F c i) = 3 := (Finset.mem_filter.mp hi).2
    let N := exteriorNbrs G (F c i)
    have hcN : c ∈ N := Finset.mem_filter.mpr ⟨hc,adj_symm.mpr (adj_flip _ _)⟩
    have hN : N.card = 3 := by
      change (G.Y.filter (Adj (F c i))).card = 3
      rw [← G.yDeg_eq_adj,hi3]
    have hsub : Z.filter (fun x => i ∈ exteriorDirs G x) ⊆ N.erase c := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have ox := hZ x hx'.1
      have sx := owner_port_spec G c x ox i hx'.2
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_filter.mpr ⟨ox.1,sx.2.1⟩⟩
      intro heq
      have hh := ox.2.1
      rw [heq] at hh
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hcN
    change ((Z.filter (fun x => i ∈ exteriorDirs G x)).card : Int) ≤ 2
    omega
  have hUports : ∀ x ∈ U, D234.filter (fun i => i ∈ exteriorDirs G x) = exteriorDirs G x := by
    intro x hx
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hi
      have hspec := owner_port_spec G c x (hU x hx) i hi
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hspec.1⟩
      have hd : G.yDeg (F c i) = 2 ∨ G.yDeg (F c i) = 3 ∨ G.yDeg (F c i) = 4 := by
        rcases (hu x hx).2 with h24 | h33
        · have h := hspec.2.2
          rw [h24] at h
          simp at h
          omega
        · have h := hspec.2.2
          rw [h33] at h
          simp at h
          omega
      refine ⟨?_,hi⟩
      rcases hd with h2 | h3 | h4
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiD,h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiD,h3⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiD,h4⟩)
  have hBports : ∀ x ∈ B, D3.filter (fun i => i ∈ exteriorDirs G x) = exteriorDirs G x := by
    intro x hx
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hi
      have hs := owner_port_spec G c x (hB x hx) i hi
      have hk := hs.2.2
      rw [hb x hx] at hk
      simp at hk
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.1⟩,hk⟩,hi⟩
  have hZports : ∀ x ∈ Z, ∀ k : Nat,
      (D.filter (fun i => G.yDeg (F c i) = k)).filter (fun i => i ∈ exteriorDirs G x) =
        (exteriorDirs G x).filter (fun i => G.yDeg (F c i) = k) := by
    intro x hx k
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hk⟩,hi⟩
      exact ⟨hi,hk⟩
    · rintro ⟨hi,hk⟩
      have hs := owner_port_spec G c x (hZ x hx) i hi
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.1⟩,hk⟩,hi⟩
  have hUsum : (∑ i ∈ D234, u i) = 2*(U.card : Int) := by
    calc
      _ = ∑ x ∈ U, ((D234.filter (fun i => i ∈ exteriorDirs G x)).card : Int) :=
        owner_port_mass_sum U D234 (exteriorDirs G)
      _ = ∑ _x ∈ U, (2 : Int) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hUports x hx,exteriorDirs_card,(hU x hx).2.1]
        rfl
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hBsum : (∑ i ∈ D3, b i) = 2*(B.card : Int) := by
    calc
      _ = ∑ x ∈ B, ((D3.filter (fun i => i ∈ exteriorDirs G x)).card : Int) :=
        owner_port_mass_sum B D3 (exteriorDirs G)
      _ = ∑ _x ∈ B, (2 : Int) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hBports x hx,exteriorDirs_card,(hB x hx).2.1]
        rfl
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hZsum (k : Nat) (hk : k = 2 ∨ k = 3) :
      (∑ i ∈ D.filter (fun i => G.yDeg (F c i) = k), z i) = (Z.card : Int) := by
    calc
      _ = ∑ x ∈ Z, (((D.filter (fun i => G.yDeg (F c i) = k)).filter
        (fun i => i ∈ exteriorDirs G x)).card : Int) :=
        owner_port_mass_sum Z _ (exteriorDirs G)
      _ = ∑ _x ∈ Z, (1 : Int) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hZports x hx k,owner_port_count G c x (hZ x hx) k,hz x hx]
        rcases hk with rfl | rfl <;> decide
      _ = _ := by simp
  have hZsum2 : (∑ i ∈ D2, z i) = (Z.card : Int) := hZsum 2 (Or.inl rfl)
  have hZsum3 : (∑ i ∈ D3, z i) = (Z.card : Int) := hZsum 3 (Or.inr rfl)
  have hsquare := owner_square_fibre_cap G c (U ∪ Z) ho
  rw [Finset.card_union_of_disjoint hUZ] at hsquare
  have hBUcard := Finset.card_le_card hBU
  have hG1port : 2*(B.card : Int) ≤ (D3.card : Int) := by
    rw [← hBsum]
    calc
      _ ≤ ∑ _i ∈ D3, (1 : Int) := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_trans (hbRow i) (huRow i)
      _ = _ := by simp
  have hG2port2 : (Z.card : Int) ≤ (D2.card : Int) := by
    rw [← hZsum2]
    calc
      _ ≤ ∑ _i ∈ D2, (1 : Int) := Finset.sum_le_sum hzRow2
      _ = _ := by simp
  have hG2port3 : (Z.card : Int) ≤ 2*(D3.card : Int) := by
    rw [← hZsum3]
    calc
      _ ≤ ∑ _i ∈ D3, (2 : Int) := Finset.sum_le_sum hzRow3
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hD2sub : D2 ⊆ D234 := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hZsum234 : (∑ i ∈ D234, if i ∈ D2 then z i else 0) = (Z.card : Int) := by
    rw [← Finset.sum_filter]
    have hEq : D234.filter (fun i => i ∈ D2) = D2 := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hi => ⟨hD2sub hi,hi⟩⟩
    rw [hEq,hZsum2]
  have hG3port : 2*(U.card : Int)+(Z.card : Int) ≤ (D234.card : Int) := by
    rw [← hUsum,← hZsum234,← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ D234, (1 : Int) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h2 : i ∈ D2
        · rw [if_pos h2]
          by_cases hup : 0 < u i
          · rw [hSepRow i hup]
            have h := huRow i
            omega
          · have h := hzRow2 i h2
            omega
        · simp [h2,huRow i]
      _ = _ := by simp
  have hG4port : 4*(B.card : Int)+(Z.card : Int) ≤ 2*(D3.card : Int) := by
    have hsum : (∑ i ∈ D3, (2*b i+z i)) = 4*(B.card : Int)+(Z.card : Int) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hBsum,hZsum3]
      ring
    rw [← hsum]
    calc
      _ ≤ ∑ _i ∈ D3, (2 : Int) := by
        apply Finset.sum_le_sum
        intro i hi
        have hbu := hbRow i
        have hu := huRow i
        by_cases hup : 0 < u i
        · rw [hSepRow i hup]
          omega
        · have hz := hzRow3 i hi
          omega
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  change (B.card : Int) ≤ min _ _ ∧ _ ≤ min _ _ ∧ _ ≤ min _ _ ∧ _ ≤ _
  rw [← hD2,← hD3,← hD4]
  omega

#print axioms owner_port_spec
#print axioms owner_port_count
#print axioms owner_square_fibre_cap
#print axioms owner_port_mass_sum
#print axioms owner_local_pack

/-- A back port cannot participate in a three-S square at the target:
    the two other source directions give exterior corners, and every
    outside-direction diagonal hit forces the other target port exterior. -/
theorem pure_back_direction_inactive (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 3)
    (he : G.eps1 x = 0) (hq : G.rCount x = 0) (ht : squareCount G x = 0)
    (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : exteriorDirs G x = {a,b,c}) :
    a ∉ activeDirs G (F (F (F x a) b) c) := by
  intro ha
  obtain ⟨j,hja,hjS,hit⟩ := (Finset.mem_filter.mp ha).2
  have hback : F (F (F (F x a) b) c) a = F (F x b) c := by
    rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self]
  rw [hback] at hit
  have hbY : F x b ∈ G.Y := by
    have hm : b ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  have hcY : F x c ∈ G.Y := by
    have hm : c ∈ exteriorDirs G x := by rw [hD]; simp
    exact (Finset.mem_filter.mp hm).2
  by_cases hjb : j = b
  · subst j
    rw [flip_comm (F x b) c b,flip_self] at hit
    exact G.mem_Y.mp hcY hit
  by_cases hjc : j = c
  · subst j
    rw [flip_self] at hit
    exact G.mem_Y.mp hbY hit
  exact G.mem_Y.mp (pure_diagonal_hit_forces_exterior G hcard x hx hr he hq ht
    a b c j hab hac hbc hja hjb hjc hD hit) hjS

#print axioms pure_back_direction_inactive

set_option maxHeartbeats 4000000 in
/-- The four owner cuts follow together from actual opposite fibres.
    No capacity hypotheses or symmetry assumptions are supplied. -/
theorem actualG1234_sum (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) :
    (∑ x ∈ G.Y, actualG1 G x) ≤ 0 ∧
    (∑ x ∈ G.Y, actualG2 G x) ≤ 0 ∧
    (∑ x ∈ G.Y, actualG3 G x) ≤ 0 ∧
    (∑ x ∈ G.Y, actualG4 G x) ≤ 0 := by
  classical
  let P (x : Fin 9 → Bool) : Prop := G.yDeg x = 2 ∧ G.eps1 x = 0 ∧
    G.rCount x = 1 ∧ squareCount G x = 1
  let Q (x : Fin 9 → Bool) : Prop := G.yDeg x = 2 ∧ G.eps1 x = 1 ∧
    G.rCount x = 0 ∧ squareCount G x = 1
  let U := G.Y.filter P
  let Z := G.Y.filter Q
  let B := G.Y.filter (fun x => P x ∧ actualProfile G x = [3,3])
  let f (x : Fin 9 → Bool) := G.yn2Corner (by decide) x
  let Uc (c : Fin 9 → Bool) := U.filter (fun x => f x = c)
  let Zc (c : Fin 9 → Bool) := Z.filter (fun x => f x = c)
  let Bc (c : Fin 9 → Bool) := B.filter (fun x => f x = c)
  have hBU : B ⊆ U := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩
  have hUZ : Disjoint U Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    have hu := (Finset.mem_filter.mp hx).2
    have hz' := (Finset.mem_filter.mp hz).2
    change G.yDeg x = 2 ∧ G.eps1 x = 0 ∧ G.rCount x = 1 ∧ squareCount G x = 1 at hu
    change G.yDeg x = 2 ∧ G.eps1 x = 1 ∧ G.rCount x = 0 ∧ squareCount G x = 1 at hz'
    omega
  have hUdata : ∀ x ∈ U, f x ∈ G.Y ∧ 7 ≤ G.yDeg (f x) ∧
      (actualProfile G x = [2,4] ∨ actualProfile G x = [3,3]) := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    obtain ⟨hr,he,hq,ht⟩ := h.2
    obtain ⟨a,b,hab,hD,hc,hh,_,_,_,_,_⟩ := unmarked_B_geometry G hcard x h.1 hr he hq ht
    have hf : f x = F (F x a) b := degreeTwo_opposite_eq G x h.1 hr a b hab hD
    exact ⟨by rwa [hf],by rwa [hf],unmarked_B_profile G hcard hsnake x h.1 hr he hq ht⟩
  have hZdata : ∀ x ∈ Z, f x ∈ G.Y ∧ 8 ≤ G.yDeg (f x) ∧
      actualProfile G x = [2,3] := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    obtain ⟨hr,he,hq,ht⟩ := h.2
    obtain ⟨a,b,hab,hD,hc,hh,_,_,_,_⟩ := marked_degreeTwo_geometry G hcard x h.1 hr he hq
    have hf : f x = F (F x a) b := degreeTwo_opposite_eq G x h.1 hr a b hab hD
    exact ⟨by rwa [hf],by rwa [hf],(marked_B_profile G hcard hsnake x h.1 hr he hq).2⟩
  let cap1 (c : Fin 9 → Bool) : Int := if G.yDeg c ≥ 7 then
    min (squareCount G c : Int) (count (actualProfile G c) 3 / 2) else 0
  let cap2 (c : Fin 9 → Bool) : Int := if G.yDeg c ≥ 8 then
    min (squareCount G c : Int) (min (count (actualProfile G c) 2) (2*count (actualProfile G c) 3)) else 0
  let cap3 (c : Fin 9 → Bool) : Int := if G.yDeg c ≥ 7 then
    min (2*(squareCount G c : Int)) (count (actualProfile G c) 2 +
      count (actualProfile G c) 3 + count (actualProfile G c) 4) else 0
  let cap4 (c : Fin 9 → Bool) : Int := if G.yDeg c ≥ 7 then
    2*count (actualProfile G c) 3 else 0
  have hlocal : ∀ c ∈ G.Y, ((Bc c).card : Int) ≤ cap1 c ∧
      ((Zc c).card : Int) ≤ cap2 c ∧
      2*((Uc c).card : Int)+((Zc c).card : Int) ≤ cap3 c ∧
      4*((Bc c).card : Int)+((Zc c).card : Int) ≤ cap4 c := by
    intro c hc
    have hBsub : Bc c ⊆ Uc c := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hBU (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    have hdis : Disjoint (Uc c) (Zc c) := by
      apply Finset.disjoint_left.mpr
      intro x hx hz
      exact (Finset.disjoint_left.mp hUZ) (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hz).1
    have hZempty : ¬ 8 ≤ G.yDeg c → Zc c = ∅ := by
      intro hn
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := Finset.mem_filter.mp hx
      have hh := (hZdata x h.1).2.1
      rw [h.2] at hh
      exact hn hh
    by_cases h7 : 7 ≤ G.yDeg c
    · have ho : ∀ x ∈ Uc c ∪ Zc c, OwnerAt G c x := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · have h := Finset.mem_filter.mp hx
          have hu := Finset.mem_filter.mp h.1
          exact ⟨hu.1,hu.2.1,hu.2.2.2.2,h.2⟩
        · have h := Finset.mem_filter.mp hx
          have hz := Finset.mem_filter.mp h.1
          exact ⟨hz.1,hz.2.1,hz.2.2.2.2,h.2⟩
      have hu : ∀ x ∈ Uc c, G.eps1 x = 0 ∧
          (actualProfile G x = [2,4] ∨ actualProfile G x = [3,3]) := by
        intro x hx
        have h := (Finset.mem_filter.mp hx).1
        exact ⟨(Finset.mem_filter.mp h).2.2.1,(hUdata x h).2.2⟩
      have hz : ∀ x ∈ Zc c, actualProfile G x = [2,3] :=
        fun x hx => (hZdata x (Finset.mem_filter.mp hx).1).2.2
      have hb : ∀ x ∈ Bc c, actualProfile G x = [3,3] :=
        fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
      have h := owner_local_pack G c hc h7 (Uc c) (Zc c) (Bc c) hdis hBsub ho hu hz hb
      dsimp only at h
      by_cases h8 : 8 ≤ G.yDeg c
      · simpa [cap1,cap2,cap3,cap4,h7,h8] using h
      · have hze := hZempty h8
        refine ⟨?_,?_,?_,?_⟩
        · simpa [cap1,h7] using h.1
        · simp [cap2,h8,hze]
        · simpa [cap3,h7] using h.2.2.1
        · simpa [cap4,h7] using h.2.2.2
    · have hue : Uc c = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h := Finset.mem_filter.mp hx
        have hh := (hUdata x h.1).2.1
        rw [h.2] at hh
        exact h7 hh
      have hbe : Bc c = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hh := hBsub hx
        rw [hue] at hh
        simp at hh
      have h8 : ¬ 8 ≤ G.yDeg c := by omega
      simp [cap1,cap2,cap3,cap4,h7,h8,hue,hbe,hZempty h8]
  have hUtr : (∑ c ∈ G.Y, ((Uc c).card : Int)) = U.card :=
    finite_transport_card U G.Y f (fun x hx => (hUdata x hx).1)
  have hZtr : (∑ c ∈ G.Y, ((Zc c).card : Int)) = Z.card :=
    finite_transport_card Z G.Y f (fun x hx => (hZdata x hx).1)
  have hBtr : (∑ c ∈ G.Y, ((Bc c).card : Int)) = B.card :=
    finite_transport_card B G.Y f (fun x hx => (hUdata x (hBU hx)).1)
  have hUs : (∑ x ∈ G.Y, actualU G x) = U.card := by
    rw [← incidence_indicator G.Y P]
    apply Finset.sum_congr rfl
    intro x hx
    simp [actualU,P,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
  have hZs : (∑ x ∈ G.Y, actualZ G x) = Z.card := by
    rw [← incidence_indicator G.Y Q]
    apply Finset.sum_congr rfl
    intro x hx
    simp [actualZ,Q,flag,Bool.and_eq_true,beq_iff_eq,and_assoc]
  have hBs : (∑ x ∈ G.Y, actualB33 G x) = B.card := by
    rw [← incidence_indicator G.Y (fun x => P x ∧ actualProfile G x = [3,3])]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hu : P x <;> by_cases hb : actualProfile G x = [3,3] <;>
      simp [actualB33,actualU,P,flag,Bool.and_eq_true,beq_iff_eq,and_assoc] at hu ⊢ <;>
      simp_all
  have h1 := Finset.sum_le_sum (fun c hc => (hlocal c hc).1)
  have h2 := Finset.sum_le_sum (fun c hc => (hlocal c hc).2.1)
  have h3 := Finset.sum_le_sum (fun c hc => (hlocal c hc).2.2.1)
  have h4 := Finset.sum_le_sum (fun c hc => (hlocal c hc).2.2.2)
  rw [hBtr] at h1
  rw [hZtr] at h2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hUtr,hZtr] at h3
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hBtr,hZtr] at h4
  refine ⟨?_,?_,?_,?_⟩
  · change (Finset.sum G.Y (fun x => actualB33 G x - cap1 x)) ≤ 0
    rw [Finset.sum_sub_distrib,hBs]
    omega
  · change (Finset.sum G.Y (fun x => actualZ G x - cap2 x)) ≤ 0
    rw [Finset.sum_sub_distrib,hZs]
    omega
  · change (Finset.sum G.Y (fun x => 2*actualU G x + actualZ G x - cap3 x)) ≤ 0
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hUs,hZs]
    omega
  · change (Finset.sum G.Y (fun x => 4*actualB33 G x + actualZ G x - cap4 x)) ≤ 0
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hBs,hZs]
    omega

#print axioms actualG1234_sum


/- S022: closure transport, triple isolation and path-index counting. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- A pure source has three distinct exterior directions. -/
theorem pure_dirs_triple (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hr : G.yDeg x = 3) :
    ∃ a b c : Fin 9, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ exteriorDirs G x = {a,b,c} := by
  classical
  let D := exteriorDirs G x
  have hD : D.card = 3 := (exteriorDirs_card G x).trans hr
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have h2 : (D.erase a).card = 2 := by
    have hh := Finset.card_erase_add_one ha
    omega
  obtain ⟨b,c,hbc,hbcD⟩ := Finset.card_eq_two.mp h2
  have hb : b ∈ D.erase a := by rw [hbcD]; simp
  have hc : c ∈ D.erase a := by rw [hbcD]; simp
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
  have hac : a ≠ c := Ne.symm (Finset.mem_erase.mp hc).1
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  change D = {a,b,c}
  rw [← hbcD,Finset.insert_erase ha]

/-- All three back ports are simultaneously isolated, with the identical
    target for every permutation of the source triple. -/
theorem pure_threeFace_isolated (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hr : G.yDeg x = 3)
    (he : G.eps1 x = 0) (hq : G.rCount x = 0) (ht : squareCount G x = 0)
    (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : exteriorDirs G x = {a,b,c}) :
    let y := F (F (F x a) b) c
    y ∈ G.Y ∧ exteriorDirs G x ⊆ snakeDirs G y \ activeDirs G y := by
  classical
  let y := F (F (F x a) b) c
  have htgt := pure_threeFace_target G x a b c hab hac hbc hD ht
  have ha := pure_back_direction_inactive G hcard x hx hr he hq ht a b c hab hac hbc hD
  have hDba : exteriorDirs G x = {b,a,c} := by
    rw [hD]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb := pure_back_direction_inactive G hcard x hx hr he hq ht b a c
    hab.symm hbc hac hDba
  rw [flip_comm x b a] at hb
  have hDca : exteriorDirs G x = {c,a,b} := by
    rw [hD]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hc := pure_back_direction_inactive G hcard x hx hr he hq ht c a b
    hac.symm hbc.symm hab hDca
  rw [flip_comm x c a,flip_comm (F x a) c b] at hc
  refine ⟨htgt.1,?_⟩
  intro i hi
  rw [hD] at hi
  refine Finset.mem_sdiff.mpr ⟨htgt.2 hi,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- The three labelled back ports reconstruct the source without any
    assumption about the target's other snake neighbours. -/
theorem pure_threeFace_reconstruct (x : Fin 9 → Bool) (a b c : Fin 9) :
    F (F (F (F (F (F x a) b) c) a) b) c = x := by
  rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self,
    flip_comm (F x b) c b,flip_self,flip_self]

/-- Opposite degree is at most six by the three distinct S back ports. -/
theorem pure_target_degree_upper (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : exteriorDirs G x = {a,b,c}) (ht : squareCount G x = 0) :
    G.yDeg (F (F (F x a) b) c) ≤ 6 := by
  have hs := (pure_threeFace_target G x a b c hab hac hbc hD ht).2
  have h := Finset.card_le_card hs
  rw [snakeDirs_card] at h
  have h3 := exteriorDirs_card G x
  rw [hD] at h3
  have hc3 : ({a,b,c} : Finset (Fin 9)).card = 3 := by simp [hab,hac,hbc]
  rw [hc3] at h
  have hd := G.sDeg_add_yDeg (F (F (F x a) b) c)
  omega

/-- Nonbacktracking paths of six edges in a line have index gap six.
    This is the index argument for a double-hit column, independent
    of the coordinate geometry that supplies its seven vertices. -/
theorem six_step_index_gap (a b c d e f g : Nat)
    (h1 : a+1=b ∨ b+1=a) (h2 : b+1=c ∨ c+1=b)
    (h3 : c+1=d ∨ d+1=c) (h4 : d+1=e ∨ e+1=d)
    (h5 : e+1=f ∨ f+1=e) (h6 : f+1=g ∨ g+1=f)
    (h02 : a ≠ c) (h13 : b ≠ d) (h24 : c ≠ e)
    (h35 : d ≠ f) (h46 : e ≠ g) :
    (a+1=b ∧ b+1=c ∧ c+1=d ∧ d+1=e ∧ e+1=f ∧ f+1=g) ∨
    (b+1=a ∧ c+1=b ∧ d+1=c ∧ e+1=d ∧ f+1=e ∧ g+1=f) := by
  have forward (u v w : Nat) (huv : u+1=v) (hvw : v+1=w ∨ w+1=v)
      (huw : u ≠ w) : v+1=w := by omega
  have backward (u v w : Nat) (huv : v+1=u) (hvw : v+1=w ∨ w+1=v)
      (huw : u ≠ w) : w+1=v := by omega
  rcases h1 with ha | ha
  · have hb := forward a b c ha h2 h02
    have hc := forward b c d hb h3 h13
    have hd := forward c d e hc h4 h24
    have he := forward d e f hd h5 h35
    have hf := forward e f g he h6 h46
    exact Or.inl ⟨ha,hb,hc,hd,he,hf⟩
  · have hb := backward a b c ha h2 h02
    have hc := backward b c d hb h3 h13
    have hd := backward c d e hc h4 h24
    have he := backward d e f hd h5 h35
    have hf := backward e f g he h6 h46
    exact Or.inr ⟨ha,hb,hc,hd,he,hf⟩

/-- A finite set of distinct double-column paths with endpoints among
    three diagonal indices has at most two members.  The injection into
    the larger endpoint is justified by gap six and path uniqueness;
    the minimum diagonal index is never an image. -/
theorem double_column_index_cap {α : Type*} [DecidableEq α]
    (C : Finset α) (D : Finset Nat) (lo hi : α → Nat)
    (hD : D.card = 3)
    (hends : ∀ j ∈ C, lo j ∈ D ∧ hi j ∈ D ∧ lo j + 6 = hi j)
    (hinj : ∀ j ∈ C, ∀ k ∈ C, lo j = lo k → hi j = hi k → j = k) :
    C.card ≤ 2 := by
  classical
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  let m := D.min' hne
  have hm : m ∈ D := Finset.min'_mem D hne
  have hmap : ∀ j ∈ C, hi j ∈ D.erase m := by
    intro j hj
    obtain ⟨hl,hh,hgap⟩ := hends j hj
    have hmin : m ≤ lo j := Finset.min'_le D _ hl
    exact Finset.mem_erase.mpr ⟨by omega,hh⟩
  have hinj' : Set.InjOn hi ↑C := by
    intro j hj k hk he
    have h1 := (hends j hj).2.2
    have h2 := (hends k hk).2.2
    exact hinj j hj k hk (by omega) he
  have hcap := Finset.card_le_card_of_injOn hi hmap hinj'
  have hcard := Finset.card_erase_add_one hm
  omega

/-- Small triple-family sizes, together with the four-set overlap rule
    and the existing five-set double count, give the exact budget. -/
theorem triple_family_small_cap {α : Type*} [DecidableEq α]
    (D : Finset α) (T : Finset (Finset α)) (hD : D.card ≤ 5)
    (hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 3)
    (hfour : ∀ B ⊆ D, B.card = 4 → (T.filter (fun A => A ⊆ B)).card ≤ 2) :
    T.card ≤ (if D.card = 3 then 1 else if D.card = 4 then 2
      else if D.card = 5 then 5 else 0) := by
  classical
  by_cases h3 : D.card = 3
  · simp only [h3,if_true]
    apply Finset.card_le_one.mpr
    intro A hA B hB
    have ha := Finset.eq_of_subset_of_card_le (hT A hA).1 (by rw [(hT A hA).2,h3])
    have hb := Finset.eq_of_subset_of_card_le (hT B hB).1 (by rw [(hT B hB).2,h3])
    exact ha.trans hb.symm
  by_cases h4 : D.card = 4
  · simp only [h3,h4,if_false,if_true]
    have hh := hfour D (fun _ h => h) h4
    have he : T.filter (fun A => A ⊆ D) = T := by
      apply Finset.filter_eq_self.mpr
      exact fun A hA => (hT A hA).1
    rwa [he] at hh
  by_cases h5 : D.card = 5
  · simp only [h3,h4,h5,if_false,if_true]
    exact triple_family_five_cap D T h5 hT hfour
  simp only [h3,h4,h5,if_false]
  by_contra hn
  have hp : 0 < T.card := by omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp hp
  have hsub := Finset.card_le_card (hT A hA).1
  have hcard := (hT A hA).2
  omega

#print axioms pure_dirs_triple
#print axioms pure_threeFace_isolated
#print axioms pure_threeFace_reconstruct
#print axioms pure_target_degree_upper
#print axioms six_step_index_gap
#print axioms double_column_index_cap
#print axioms triple_family_small_cap


/-- Canonical translation by a direction set; no chosen order of the
    three coordinates enters the transport map. -/
@[expose] def faceTranslate (x : Fin 9 → Bool) (D : Finset (Fin 9)) : Fin 9 → Bool :=
  fun i => if i ∈ D then !x i else x i

theorem faceTranslate_involutive (x : Fin 9 → Bool) (D : Finset (Fin 9)) :
    faceTranslate (faceTranslate x D) D = x := by
  funext i
  by_cases hi : i ∈ D <;> simp [faceTranslate,hi]

theorem faceTranslate_triple (x : Fin 9 → Bool) (a b c : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceTranslate x {a,b,c} = F (F (F x a) b) c := by
  funext i
  by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;>
    simp_all [faceTranslate,LeapsInBounds.Proofs.HypercubeShell.flip]

@[expose] def PureSource (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Prop :=
  x ∈ G.Y ∧ G.yDeg x = 3 ∧ G.eps1 x = 0 ∧ G.rCount x = 0 ∧ squareCount G x = 0

local instance (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Decidable (PureSource G x) := by
  unfold PureSource
  infer_instance

@[expose] def pureOpposite (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Fin 9 → Bool :=
  faceTranslate x (exteriorDirs G x)

theorem pureOpposite_geometry (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : PureSource G x) :
    pureOpposite G x ∈ G.Y ∧
    exteriorDirs G x ⊆ snakeDirs G (pureOpposite G x) \ activeDirs G (pureOpposite G x) ∧
    G.yDeg (pureOpposite G x) ≤ 6 ∧
    faceTranslate (pureOpposite G x) (exteriorDirs G x) = x := by
  obtain ⟨a,b,c,hab,hac,hbc,hD⟩ := pure_dirs_triple G x hx.2.1
  have hEq : pureOpposite G x = F (F (F x a) b) c := by
    unfold pureOpposite
    rw [hD,faceTranslate_triple x a b c hab hac hbc]
  have hh := pure_threeFace_isolated G hcard x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
    hx.2.2.2.2 a b c hab hac hbc hD
  refine ⟨?_,?_,?_,?_⟩
  · rw [hEq]
    exact hh.1
  · rw [hEq]
    exact hh.2
  · rw [hEq]
    exact pure_target_degree_upper G x a b c hab hac hbc hD hx.2.2.2.2
  · exact faceTranslate_involutive x (exteriorDirs G x)

/-- Two different triples of one four-set differ by exchanging the
    missing direction. The two source positions are then a base-lateral
    pair. This identity does not assume any geometry or colouring. -/
theorem faceTranslate_exchange (y : Fin 9 → Bool) (A B : Finset (Fin 9))
    (j i : Fin 9) (hj : j ∉ A) (hi : i ∈ A) (hB : B = insert j A) :
    faceTranslate y (B.erase i) = F (F (faceTranslate y A) j) i := by
  funext k
  by_cases hki : k = i
  · subst k
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hB,faceTranslate,LeapsInBounds.Proofs.HypercubeShell.flip,hi,hij]
  by_cases hkj : k = j
  · subst k
    simp [hB,faceTranslate,LeapsInBounds.Proofs.HypercubeShell.flip,hj,hki]
  · simp [hB,faceTranslate,LeapsInBounds.Proofs.HypercubeShell.flip,hki,hkj]

/-- Actual four-set overlap: three pure source triples in the same
    four-set would give two Y laterals at a pure source's S base. -/
theorem pure_four_overlap (G : CubeSubgraph 9) (y : Fin 9 → Bool)
    (T : Finset (Finset (Fin 9)))
    (hT : ∀ A ∈ T, A.card = 3 ∧ PureSource G (faceTranslate y A) ∧
      exteriorDirs G (faceTranslate y A) = A)
    (B : Finset (Fin 9)) (hB : B.card = 4) :
    (T.filter (fun A => A ⊆ B)).card ≤ 2 := by
  classical
  let R := T.filter (fun A => A ⊆ B)
  by_cases hR : R.Nonempty
  · obtain ⟨A,hA⟩ := hR
    have hAt := hT A (Finset.mem_filter.mp hA).1
    have hAB := (Finset.mem_filter.mp hA).2
    have hdiff : (B \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hAB,hB,hAt.1]
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hdiff
    have hjm : j ∈ B \ A := by rw [hj]; simp
    have hjB := (Finset.mem_sdiff.mp hjm).1
    have hjA := (Finset.mem_sdiff.mp hjm).2
    have hBeq : B = insert j A := by
      ext k
      constructor
      · intro hk
        by_cases hkA : k ∈ A
        · exact Finset.mem_insert_of_mem hkA
        · have hk' : k ∈ B \ A := Finset.mem_sdiff.mpr ⟨hk,hkA⟩
          rw [hj,Finset.mem_singleton] at hk'
          exact Finset.mem_insert.mpr (Or.inl hk')
      · intro hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hjB
        · exact hAB hk
    let x := faceTranslate y A
    have hx : PureSource G x := hAt.2.1
    have hxD : exteriorDirs G x = A := hAt.2.2
    have hjs : j ∈ snakeDirs G x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,snake_dir_of_not_exterior G x j (by rwa [hxD])⟩
    have hlat := pure_base_laterals G x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 j hjs
    rw [hxD] at hlat
    let L := A.filter (fun i => F (F x j) i ∈ G.Y)
    have hL : L.card = 1 := hlat
    have hother : ∀ C ∈ R.erase A, ∃ i ∈ L, C = B.erase i := by
      intro C hC
      have hCA := (Finset.mem_erase.mp hC).1
      have hCr := Finset.mem_filter.mp (Finset.mem_erase.mp hC).2
      have hCt := hT C hCr.1
      have hcd : (B \ C).card = 1 := by
        rw [Finset.card_sdiff_of_subset hCr.2,hB,hCt.1]
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcd
      have him : i ∈ B \ C := by rw [hi]; simp
      have hiB := (Finset.mem_sdiff.mp him).1
      have hiC := (Finset.mem_sdiff.mp him).2
      have hCe : C = B.erase i := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_erase.mpr ⟨fun he => hiC (he ▸ hk),hCr.2 hk⟩
        · intro hk
          obtain ⟨hne,hkB⟩ := Finset.mem_erase.mp hk
          by_contra hkC
          have hh : k ∈ B \ C := Finset.mem_sdiff.mpr ⟨hkB,hkC⟩
          rw [hi,Finset.mem_singleton] at hh
          exact hne hh
      have hiA : i ∈ A := by
        rw [hBeq] at hiB
        rcases Finset.mem_insert.mp hiB with he | he
        · exfalso
          apply hCA
          rw [hCe,he,hBeq,Finset.erase_insert hjA]
        · exact he
      have hxy : faceTranslate y C = F (F x j) i := by
        rw [hCe,faceTranslate_exchange y A B j i hjA hiA hBeq]
      have hyC : faceTranslate y C ∈ G.Y := hCt.2.1.1
      rw [hxy] at hyC
      exact ⟨i,Finset.mem_filter.mpr ⟨hiA,hyC⟩,hCe⟩
    have hsmall : (R.erase A).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro C hC C' hC'
      obtain ⟨i,hi,hCe⟩ := hother C hC
      obtain ⟨i',hi',hCe'⟩ := hother C' hC'
      have he : i = i' := Finset.card_le_one.mp (by omega : L.card ≤ 1) i hi i' hi'
      rw [hCe,hCe',he]
    have he := Finset.card_erase_add_one hA
    change R.card ≤ 2
    omega
  · have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    change R.card ≤ 2
    simp [he]

/-- Actual sources in a target fibre embed into isolated triples. -/
theorem pure_fibre_card (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (y : Fin 9 → Bool) (hy : 4 ≤ G.yDeg y) :
    let O := G.Y.filter (fun x => PureSource G x ∧ pureOpposite G x = y)
    let D := snakeDirs G y \ activeDirs G y
    O.card ≤ if D.card = 3 then 1 else if D.card = 4 then 2
      else if D.card = 5 then 5 else 0 := by
  classical
  let O := G.Y.filter (fun x => PureSource G x ∧ pureOpposite G x = y)
  let D := snakeDirs G y \ activeDirs G y
  let T := O.image (exteriorDirs G)
  have hspec : ∀ x ∈ O, PureSource G x ∧ pureOpposite G x = y :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hinj : Set.InjOn (exteriorDirs G) ↑O := by
    intro x hx z hz he
    have hx' := (pureOpposite_geometry G hcard x (hspec x hx).1).2.2.2
    have hz' := (pureOpposite_geometry G hcard z (hspec z hz).1).2.2.2
    rw [(hspec x hx).2,he] at hx'
    rw [(hspec z hz).2] at hz'
    exact hx'.symm.trans hz'
  have hTcard : T.card = O.card := Finset.card_image_of_injOn hinj
  have hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 3 := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    have hh := pureOpposite_geometry G hcard x (hspec x hx).1
    rw [(hspec x hx).2] at hh
    exact ⟨hh.2.1,(exteriorDirs_card G x).trans (hspec x hx).1.2.1⟩
  have hsource : ∀ A ∈ T, A.card = 3 ∧ PureSource G (faceTranslate y A) ∧
      exteriorDirs G (faceTranslate y A) = A := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    have hh := (pureOpposite_geometry G hcard x (hspec x hx).1).2.2.2
    rw [(hspec x hx).2] at hh
    rw [hh]
    exact ⟨(exteriorDirs_card G x).trans (hspec x hx).1.2.1,(hspec x hx).1,rfl⟩
  have hD : D.card ≤ 5 := by
    have hh : D.card ≤ (snakeDirs G y).card :=
      Finset.card_le_card (Finset.sdiff_subset : D ⊆ snakeDirs G y)
    rw [snakeDirs_card] at hh
    have hd := G.sDeg_add_yDeg y
    exact hh.trans (by omega : G.sDeg y ≤ 5)
  have hc := triple_family_small_cap D T hD hT
    (fun B _ hB => pure_four_overlap G y T hsource B hB)
  rw [hTcard] at hc
  exact hc

#print axioms faceTranslate_involutive
#print axioms faceTranslate_triple
#print axioms pureOpposite_geometry
#print axioms faceTranslate_exchange
#print axioms pure_four_overlap
#print axioms pure_fibre_card


/-- A diagonal hit forces its own source lateral to be in S.  If that
    lateral were missing, the other two would be S, and the hit would
    have three S neighbours including its diagonal. -/
theorem pure_hit_own_lateral (G : CubeSubgraph 9)
    (x : Fin 9 → Bool) (hx : PureSource G x)
    (a b c j : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hD : exteriorDirs G x = {a,b,c})
    (hHit : F (F (F x b) c) j ∈ G.S) :
    F (F x j) a ∈ G.S := by
  classical
  let v := F x j
  let w := F (F v b) c
  have hvS : v ∈ G.S := snake_dir_of_not_exterior G x j
    (by rw [hD]; simp [hja,hjb,hjc])
  have hj : j ∈ snakeDirs G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvS⟩
  have hl := pure_base_laterals G x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 j hj
  rw [hD] at hl
  let L := ({a,b,c} : Finset (Fin 9)).filter (fun i => F v i ∈ G.Y)
  have hL : L.card = 1 := hl
  by_contra hn
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨by simp,G.mem_Y.mpr hn⟩
  have hbS : F v b ∈ G.S := by
    by_contra h
    have hbL : b ∈ L := Finset.mem_filter.mpr ⟨by simp,G.mem_Y.mpr h⟩
    exact hab (Finset.card_le_one.mp (by omega : L.card ≤ 1) a haL b hbL)
  have hcS : F v c ∈ G.S := by
    by_contra h
    have hcL : c ∈ L := Finset.mem_filter.mpr ⟨by simp,G.mem_Y.mpr h⟩
    exact hac (Finset.card_le_one.mp (by omega : L.card ≤ 1) a haL c hcL)
  have hwS : w ∈ G.S := by
    change F (F (F x j) b) c ∈ G.S
    rw [flip_comm x j b,flip_comm (F x b) j c]
    exact hHit
  have hwb : F w b ∈ G.S := by
    change F (F (F v b) c) b ∈ G.S
    rw [flip_comm (F v b) c b,flip_self]
    exact hcS
  have hwc : F w c ∈ G.S := by
    change F (F (F v b) c) c ∈ G.S
    rw [flip_self]
    exact hbS
  have hwj : F w j ∈ G.S := by
    change F (F (F (F x j) b) c) j ∈ G.S
    rw [flip_comm (F (F x j) b) c j,flip_comm (F x j) b j,flip_self]
    have hh := (pure_threeFace_target G x a b c hab hac hbc hD hx.2.2.2.2).2
    have ha := (Finset.mem_filter.mp (hh (by simp : a ∈ ({a,b,c} : Finset (Fin 9))))).2
    rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self] at ha
    exact ha
  exact G.mem_Y.mp (three_snake_neighbors_exterior G w j b c hjb hjc hbc hwj hwb hwc) hwS

/-- Canonical inverse index for vertices of an actual snake prefix. -/
noncomputable def prefixIndex (p : Fin 242 → Fin 9 → Bool) (v : Fin 9 → Bool) : Fin 242 :=
  by
    classical
    exact if h : ∃ a : Fin 242, p a = v then Classical.choose h else 0

theorem prefixIndex_spec (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (v : Fin 9 → Bool)
    (hv : v ∈ (CubeSubgraph.ofSnake hp (by decide)).S) :
    p (prefixIndex p v) = v := by
  classical
  rw [CubeSubgraph.ofSnake_S hp (by decide)] at hv
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hv
  have he : ∃ a : Fin 242, p a = v := ⟨a,ha⟩
  simp only [prefixIndex,dif_pos he]
  exact Classical.choose_spec he

theorem prefixIndex_adj (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (u v : Fin 9 → Bool)
    (hu : u ∈ (CubeSubgraph.ofSnake hp (by decide)).S)
    (hv : v ∈ (CubeSubgraph.ofSnake hp (by decide)).S) (ha : Adj u v) :
    (prefixIndex p u).val+1 = (prefixIndex p v).val ∨
    (prefixIndex p v).val+1 = (prefixIndex p u).val := by
  have h : Adj (p (prefixIndex p u)) (p (prefixIndex p v)) := by
    rwa [prefixIndex_spec p hp u hu,prefixIndex_spec p hp v hv]
  exact (hp.2 _ _).mp h

theorem prefixIndex_ne (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (u v : Fin 9 → Bool)
    (hu : u ∈ (CubeSubgraph.ofSnake hp (by decide)).S)
    (hv : v ∈ (CubeSubgraph.ofSnake hp (by decide)).S) (hne : u ≠ v) :
    (prefixIndex p u).val ≠ (prefixIndex p v).val := by
  intro he
  apply hne
  rw [← prefixIndex_spec p hp u hu,← prefixIndex_spec p hp v hv,show
    prefixIndex p u = prefixIndex p v from Fin.ext he]

/-- A double-hit column gives a six-edge monotone path in snake indices;
    the base is exactly the midpoint.  The two hits force their own
    laterals, so no assumption about a column forest is used here. -/
theorem pure_double_column_path_full (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (a b c j : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x)
    (hD : exteriorDirs (CubeSubgraph.ofSnake hp (by decide)) x = {a,b,c})
    (ha : F (F (F x b) c) j ∈ (CubeSubgraph.ofSnake hp (by decide)).S)
    (hb : F (F (F x a) c) j ∈ (CubeSubgraph.ofSnake hp (by decide)).S) :
    let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
    let u := F (F x b) c
    let v := F (F x a) c
    let m := F x j
    let u1 := F u j
    let u2 := F m b
    let v1 := F v j
    let v2 := F m a
    (ix u+1=ix u1 ∧ ix u1+1=ix u2 ∧ ix u2+1=ix m ∧
      ix m+1=ix v2 ∧ ix v2+1=ix v1 ∧ ix v1+1=ix v) ∨
    (ix u1+1=ix u ∧ ix u2+1=ix u1 ∧ ix m+1=ix u2 ∧
      ix v2+1=ix m ∧ ix v1+1=ix v2 ∧ ix v+1=ix v1) := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let u := F (F x b) c
  let v := F (F x a) c
  let m := F x j
  let u1 := F u j
  let u2 := F m b
  let v1 := F v j
  let v2 := F m a
  let ix := fun w : Fin 9 → Bool => (prefixIndex p w).val
  have htgt := (pure_threeFace_target G x a b c hab hac hbc hD hx.2.2.2.2).2
  have hu : u ∈ G.S := by
    have hh := (Finset.mem_filter.mp (htgt (by simp : a ∈ ({a,b,c} : Finset (Fin 9))))).2
    rw [flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self] at hh
    exact hh
  have hv : v ∈ G.S := by
    have hh := (Finset.mem_filter.mp (htgt (by simp : b ∈ ({a,b,c} : Finset (Fin 9))))).2
    rw [flip_comm (F (F x a) b) c b,flip_self] at hh
    exact hh
  have hm : m ∈ G.S := snake_dir_of_not_exterior G x j
    (by rw [hD]; simp [hja,hjb,hjc])
  have hv2 : v2 ∈ G.S := pure_hit_own_lateral G x hx a b c j hab hac hbc hja hjb hjc hD ha
  have hD' : exteriorDirs G x = {b,a,c} := by
    rw [hD]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hu2 : u2 ∈ G.S := pure_hit_own_lateral G x hx b a c j hab.symm hbc hac hjb hja hjc hD' hb
  have hu1 : u1 ∈ G.S := ha
  have hv1 : v1 ∈ G.S := hb
  have hu12 : u1 = F u2 c := by
    change F (F (F x b) c) j = F (F (F x j) b) c
    rw [flip_comm x j b,flip_comm (F x b) j c]
  have hv12 : v1 = F v2 c := by
    change F (F (F x a) c) j = F (F (F x j) a) c
    rw [flip_comm x j a,flip_comm (F x a) j c]
  have h1 := prefixIndex_adj p hp u u1 hu hu1 (adj_flip _ _)
  have h2 := prefixIndex_adj p hp u1 u2 hu1 hu2 (by rw [hu12]; exact adj_symm.mpr (adj_flip _ _))
  have h3 := prefixIndex_adj p hp u2 m hu2 hm (adj_symm.mpr (adj_flip _ _))
  have h4 := prefixIndex_adj p hp m v2 hm hv2 (adj_flip _ _)
  have h5 := prefixIndex_adj p hp v2 v1 hv2 hv1 (by rw [hv12]; exact adj_flip _ _)
  have h6 := prefixIndex_adj p hp v1 v hv1 hv (adj_symm.mpr (adj_flip _ _))
  have h02 : u ≠ u2 := by
    intro he
    have he' : F u1 j = F u1 c := by
      rw [show F u1 j = u from flip_self u j,hu12,flip_self,he]
    exact hjc (flip_inj_coord he')
  have h13 : u1 ≠ m := by
    intro he
    rw [hu12] at he
    have he' : F u2 c = F u2 b := by
      rw [he,show F u2 b = m from flip_self m b]
    exact hbc (flip_inj_coord he').symm
  have h24 : u2 ≠ v2 := fun he => hab (flip_inj_coord he).symm
  have h35 : m ≠ v1 := by
    intro he
    have he' : F v2 a = F v2 c := by
      rw [show F v2 a = m from flip_self m a,← hv12,he]
    exact hac (flip_inj_coord he')
  have h46 : v2 ≠ v := by
    intro he
    have he' : F v1 c = F v1 j := by
      rw [show F v1 j = v from flip_self v j,hv12,flip_self,he]
    exact hjc (flip_inj_coord he').symm
  have h := six_step_index_gap (ix u) (ix u1) (ix u2) (ix m) (ix v2) (ix v1) (ix v)
    h1 h2 h3 h4 h5 h6
    (prefixIndex_ne p hp u u2 hu hu2 h02)
    (prefixIndex_ne p hp u1 m hu1 hm h13)
    (prefixIndex_ne p hp u2 v2 hu2 hv2 h24)
    (prefixIndex_ne p hp m v1 hm hv1 h35)
    (prefixIndex_ne p hp v2 v hv2 hv h46)
  exact h

theorem pure_double_column_path (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (a b c j : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x)
    (hD : exteriorDirs (CubeSubgraph.ofSnake hp (by decide)) x = {a,b,c})
    (ha : F (F (F x b) c) j ∈ (CubeSubgraph.ofSnake hp (by decide)).S)
    (hb : F (F (F x a) c) j ∈ (CubeSubgraph.ofSnake hp (by decide)).S) :
    let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
    let u := F (F x b) c
    let v := F (F x a) c
    let m := F x j
    (ix u+3=ix m ∧ ix m+3=ix v) ∨
    (ix v+3=ix m ∧ ix m+3=ix u) := by
  have h := pure_double_column_path_full p hp x a b c j hab hac hbc hja hjb hjc hx hD ha hb
  dsimp only at h ⊢
  omega

#print axioms pure_hit_own_lateral
#print axioms prefixIndex_spec
#print axioms prefixIndex_adj
#print axioms pure_double_column_path


/-- Complete any specified pair of distinct source directions to the
    unique three-set. -/
theorem pure_dirs_pair_complete (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (hr : G.yDeg x = 3) (a b : Fin 9) (ha : a ∈ exteriorDirs G x)
    (hb : b ∈ exteriorDirs G x) (hab : a ≠ b) :
    ∃ c : Fin 9, a ≠ c ∧ b ≠ c ∧ exteriorDirs G x = {a,b,c} := by
  classical
  let D := exteriorDirs G x
  have hD : D.card = 3 := (exteriorDirs_card G x).trans hr
  have hb' : b ∈ D.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have h2 := Finset.card_erase_add_one ha
  have h1 := Finset.card_erase_add_one hb'
  have hc : ((D.erase a).erase b).card = 1 := by
    change (D.erase a).card + 1 = D.card at h2
    omega
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hc
  have hc' : c ∈ (D.erase a).erase b := by rw [hc]; simp
  refine ⟨c,(Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm,
    (Finset.mem_erase.mp hc').1.symm,?_⟩
  change D = {a,b,c}
  calc
    D = insert a (D.erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b ((D.erase a).erase b)) := by rw [Finset.insert_erase hb']
    _ = _ := by rw [hc]

theorem pureOpposite_diagonal (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (a b c : Fin 9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : exteriorDirs G x = {a,b,c}) :
    F (pureOpposite G x) a = F (F x b) c := by
  unfold pureOpposite
  rw [hD,faceTranslate_triple x a b c hab hac hbc,
    flip_comm (F (F x a) b) c a,flip_comm (F x a) b a,flip_self]

@[expose] def pureColumnHits (G : CubeSubgraph 9) (x : Fin 9 → Bool)
    (j : Fin 9) : Finset (Fin 9) :=
  (exteriorDirs G x).filter (fun i => F (F (pureOpposite G x) i) j ∈ G.S)

theorem pure_column_hit_spec (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : PureSource G x) (j : Fin 9)
    (hj : j ∈ snakeDirs G x) (i : Fin 9) (hi : i ∈ pureColumnHits G x j) :
    F (F x j) i ∈ G.S ∧ F (pureOpposite G x) j ∈ G.Y := by
  classical
  have hiD := (Finset.mem_filter.mp hi).1
  have hhit := (Finset.mem_filter.mp hi).2
  have h2 : ((exteriorDirs G x).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hiD,exteriorDirs_card,hx.2.1]
  obtain ⟨b,c,hbc,hbcD⟩ := Finset.card_eq_two.mp h2
  have hb : b ∈ (exteriorDirs G x).erase i := by rw [hbcD]; simp
  have hc : c ∈ (exteriorDirs G x).erase i := by rw [hbcD]; simp
  have hib := (Finset.mem_erase.mp hb).1.symm
  have hic := (Finset.mem_erase.mp hc).1.symm
  have hD : exteriorDirs G x = {i,b,c} := by
    rw [← hbcD,Finset.insert_erase hiD]
  have hnot : j ∉ exteriorDirs G x :=
    fun hh => (Finset.disjoint_left.mp (directional_partition G x).1) hj hh
  have hji : j ≠ i := fun h => hnot (h.symm ▸ hiD)
  have hjb : j ≠ b := fun h => hnot (h.symm ▸ (Finset.mem_erase.mp hb).2)
  have hjc : j ≠ c := fun h => hnot (h.symm ▸ (Finset.mem_erase.mp hc).2)
  change F (F (pureOpposite G x) i) j ∈ G.S at hhit
  rw [pureOpposite_diagonal G x i b c hib hic hbc hD] at hhit
  refine ⟨pure_hit_own_lateral G x hx i b c j hib hic hbc hji hjb hjc hD hhit,?_⟩
  have hh := pure_diagonal_hit_forces_exterior G hcard x hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2 i b c j hib hic hbc hji hjb hjc hD hhit
  unfold pureOpposite
  rwa [hD,faceTranslate_triple x i b c hib hic hbc]

theorem pure_column_hits_le_two (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : PureSource G x) (j : Fin 9)
    (hj : j ∈ snakeDirs G x) : (pureColumnHits G x j).card ≤ 2 := by
  classical
  let D := exteriorDirs G x
  let A := D.filter (fun i => F (F x j) i ∈ G.S)
  let B := D.filter (fun i => F (F x j) i ∈ G.Y)
  have hb : B.card = 1 := pure_base_laterals G x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 j hj
  have hEq : A = D \ B := by
    ext i
    simp [A,B,G.mem_Y] <;> tauto
  have ha : A.card = 2 := by
    have hBsub : B ⊆ D := Finset.filter_subset _ _
    rw [hEq,Finset.card_sdiff_of_subset hBsub,hb]
    change G.yDeg x - 1 = 2
    rw [hx.2.1]
  have hsub : pureColumnHits G x j ⊆ A := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (pure_column_hit_spec G hcard x hx j hj i hi).1⟩
  exact (Finset.card_le_card hsub).trans ha.le

@[expose] def pureDoubleCols (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  (snakeDirs G x).filter (fun j => (pureColumnHits G x j).card = 2)

@[expose] def pureHitCols (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  (snakeDirs G x).filter (fun j => 0 < (pureColumnHits G x j).card)

theorem pure_double_cols_le_two (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x) :
    (pureDoubleCols (CubeSubgraph.ofSnake hp (by decide)) x).card ≤ 2 := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let y := pureOpposite G x
  let I := exteriorDirs G x
  let C := pureDoubleCols G x
  let ix := fun w : Fin 9 → Bool => (prefixIndex p w).val
  let D := I.image (fun i => ix (F y i))
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hys : I ⊆ snakeDirs G y \ activeDirs G y := (pureOpposite_geometry G hcard x hx).2.1
  have hS : ∀ i ∈ I, F y i ∈ G.S := by
    intro i hi
    have hm : i ∈ snakeDirs G y := (Finset.mem_sdiff.mp (hys hi)).1
    exact (Finset.mem_filter.mp hm).2
  have hIinj : Set.InjOn (fun i => ix (F y i)) ↑I := by
    intro i hi j hj h
    apply flip_inj_coord (v := y)
    by_contra hne
    exact prefixIndex_ne p hp _ _ (hS i hi) (hS j hj) hne h
  have hD : D.card = 3 := by
    change (I.image (fun i => ix (F y i))).card = 3
    rw [Finset.card_image_of_injOn hIinj]
    exact (exteriorDirs_card G x).trans hx.2.1
  let lo (j : Fin 9) := ix (F x j)-3
  let hi (j : Fin 9) := ix (F x j)+3
  have hends : ∀ j ∈ C, lo j ∈ D ∧ hi j ∈ D ∧ lo j + 6 = hi j := by
    intro j hj
    have hjS := (Finset.mem_filter.mp hj).1
    obtain ⟨a,b,hab,habH⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hj).2
    have ha : a ∈ pureColumnHits G x j := by rw [habH]; simp
    have hb : b ∈ pureColumnHits G x j := by rw [habH]; simp
    have haI := (Finset.mem_filter.mp ha).1
    have hbI := (Finset.mem_filter.mp hb).1
    obtain ⟨c,hac,hbc,hD'⟩ := pure_dirs_pair_complete G x hx.2.1 a b haI hbI hab
    have hnot : j ∉ I := fun hh => (Finset.disjoint_left.mp (directional_partition G x).1) hjS hh
    have hcI : c ∈ I := by change c ∈ exteriorDirs G x; rw [hD']; simp
    have hja : j ≠ a := fun h => hnot (h.symm ▸ haI)
    have hjb : j ≠ b := fun h => hnot (h.symm ▸ hbI)
    have hjc : j ≠ c := fun h => hnot (h.symm ▸ hcI)
    have hda : F y a = F (F x b) c := pureOpposite_diagonal G x a b c hab hac hbc hD'
    have hDba : exteriorDirs G x = {b,a,c} := by
      rw [hD']; ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have hdb : F y b = F (F x a) c := pureOpposite_diagonal G x b a c hab.symm hbc hac hDba
    have hha := (Finset.mem_filter.mp ha).2
    have hhb := (Finset.mem_filter.mp hb).2
    change F (F y a) j ∈ G.S at hha
    change F (F y b) j ∈ G.S at hhb
    rw [hda] at hha
    rw [hdb] at hhb
    have hpath := pure_double_column_path p hp x a b c j hab hac hbc hja hjb hjc hx hD' hha hhb
    change (ix (F (F x b) c)+3=ix (F x j) ∧ ix (F x j)+3=ix (F (F x a) c)) ∨
      (ix (F (F x a) c)+3=ix (F x j) ∧ ix (F x j)+3=ix (F (F x b) c)) at hpath
    rw [← hda,← hdb] at hpath
    have hia : ix (F y a) ∈ D := Finset.mem_image_of_mem _ haI
    have hib : ix (F y b) ∈ D := Finset.mem_image_of_mem _ hbI
    dsimp [lo,hi]
    rcases hpath with hh | hh
    · refine ⟨?_,?_,by omega⟩
      · rw [show ix (F x j)-3 = ix (F y a) by omega]; exact hia
      · rw [hh.2]; exact hib
    · refine ⟨?_,?_,by omega⟩
      · rw [show ix (F x j)-3 = ix (F y b) by omega]; exact hib
      · rw [hh.2]; exact hia
  have hinj : ∀ j ∈ C, ∀ k ∈ C, lo j = lo k → hi j = hi k → j = k := by
    intro j hj k hk _ he
    have hs : F x j ∈ G.S := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have ht : F x k ∈ G.S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    have he' : ix (F x j) = ix (F x k) := by dsimp [hi] at he; omega
    apply flip_inj_coord (v := x)
    by_contra hn
    exact prefixIndex_ne p hp _ _ hs ht hn he'
  exact double_column_index_cap C D lo hi hD hends hinj

#print axioms pure_dirs_pair_complete
#print axioms pure_column_hit_spec
#print axioms pure_column_hits_le_two
#print axioms pure_double_cols_le_two


/-- No diagonal of a pure source has an S neighbour in the source
    triple: flipping back gives the opposite or a source single. -/
theorem pure_diagonal_inside_Y (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : PureSource G x) (i j : Fin 9)
    (hi : i ∈ exteriorDirs G x) (hj : j ∈ exteriorDirs G x) :
    F (F (pureOpposite G x) i) j ∈ G.Y := by
  by_cases hij : i = j
  · subst j
    rw [flip_self]
    exact (pureOpposite_geometry G hcard x hx).1
  obtain ⟨c,hic,hjc,hD⟩ := pure_dirs_pair_complete G x hx.2.1 i j hi hj hij
  rw [pureOpposite_diagonal G x i j c hij hic hjc hD,flip_comm (F x j) c j,flip_self]
  have hc : c ∈ exteriorDirs G x := by rw [hD]; simp
  exact (Finset.mem_filter.mp hc).2

/-- Each diagonal has two column incidences, except for a diagonal that
    is a snake endpoint. No other directions contribute. -/
theorem pure_diagonal_row (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (x : Fin 9 → Bool) (hx : PureSource G x) (i : Fin 9)
    (hi : i ∈ exteriorDirs G x) :
    (((snakeDirs G x).filter (fun j => F (F (pureOpposite G x) i) j ∈ G.S)).card : Int) =
    2 - (if F (pureOpposite G x) i ∈ G.E0 then 1 else 0) := by
  classical
  let y := pureOpposite G x
  let v := F y i
  have hsub : exteriorDirs G x ⊆ snakeDirs G y \ activeDirs G y :=
    (pureOpposite_geometry G hcard x hx).2.1
  have hvdir : i ∈ snakeDirs G y := (Finset.mem_sdiff.mp (hsub hi)).1
  have hv : v ∈ G.S := (Finset.mem_filter.mp hvdir).2
  have heq : (snakeDirs G x).filter (fun j => F v j ∈ G.S) = snakeDirs G v := by
    ext j
    constructor
    · intro hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro hj
      have hs := (Finset.mem_filter.mp hj).2
      have hnot : j ∉ exteriorDirs G x := by
        intro h
        exact G.mem_Y.mp (pure_diagonal_inside_Y G hcard x hx i j hi h) hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,snake_dir_of_not_exterior G x j hnot⟩,hs⟩
  change (((snakeDirs G x).filter (fun j => F v j ∈ G.S)).card : Int) =
    2 - (if v ∈ G.E0 then 1 else 0)
  rw [heq,snakeDirs_card,G.sDeg_of_mem_S hv]
  by_cases h : v ∈ G.E0 <;> simp [h]

@[expose] def pureEndDirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  (exteriorDirs G x).filter (fun i => F (pureOpposite G x) i ∈ G.E0)

/-- Exact row/column double count: the total number of hits is six
    minus the number of endpoint diagonals, and it is also the number
    of nonempty columns plus the number of double columns. -/
theorem pure_column_incidence (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    (pureHitCols G x).card + (pureDoubleCols G x).card + (pureEndDirs G x).card = 6 := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let I := exteriorDirs G x
  let J := snakeDirs G x
  let y := pureOpposite G x
  let H := pureHitCols G x
  let C := pureDoubleCols G x
  let E := pureEndDirs G x
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hI : I.card = 3 := (exteriorDirs_card G x).trans hx.2.1
  have hswap : (∑ j ∈ J, ((pureColumnHits G x j).card : Int)) =
      ∑ i ∈ I, (((J.filter (fun j => F (F y i) j ∈ G.S)).card) : Int) := by
    change (∑ j ∈ J, ((I.filter (fun i => F (F y i) j ∈ G.S)).card : Int)) =
      ∑ i ∈ I, (((J.filter (fun j => F (F y i) j ∈ G.S)).card) : Int)
    simp_rw [← incidence_indicator]
    exact Finset.sum_comm
  have hrows : (∑ i ∈ I, (((J.filter (fun j => F (F y i) j ∈ G.S)).card) : Int)) =
      6 - (E.card : Int) := by
    calc
      _ = ∑ i ∈ I, ((2 : Int) - (if F y i ∈ G.E0 then 1 else 0)) :=
        Finset.sum_congr rfl (fun i hi => pure_diagonal_row G hcard x hx i hi)
      _ = _ := by
        rw [Finset.sum_sub_distrib,incidence_indicator]
        change (∑ _i ∈ I, (2 : Int)) - (E.card : Int) = _
        simp [hI,nsmul_eq_mul]
  have hcols : (∑ j ∈ J, ((pureColumnHits G x j).card : Int)) =
      (H.card : Int) + (C.card : Int) := by
    change _ = ((J.filter (fun j => 0 < (pureColumnHits G x j).card)).card : Int) +
      ((J.filter (fun j => (pureColumnHits G x j).card = 2)).card : Int)
    calc
      _ = ∑ j ∈ J, ((if 0 < (pureColumnHits G x j).card then (1 : Int) else 0) +
          (if (pureColumnHits G x j).card = 2 then (1 : Int) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := pure_column_hits_le_two G hcard x hx j hj
        by_cases h0 : 0 < (pureColumnHits G x j).card <;>
          by_cases h2 : (pureColumnHits G x j).card = 2 <;> simp only [h0,h2,if_true,if_false] <;> omega
      _ = _ := by rw [Finset.sum_add_distrib,incidence_indicator,incidence_indicator]
  change H.card + C.card + E.card = 6
  omega

theorem pure_target_counts (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    let y := pureOpposite G x
    3 ≤ G.yDeg y ∧ G.yDeg y ≤ 6 ∧
      (G.yDeg y = 3 → (pureEndDirs G x).card = 1 ∧
        (pureDoubleCols G x).card = 2 ∧ (pureHitCols G x).card = 3) := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let y := pureOpposite G x
  let H := pureHitCols G x
  let C := pureDoubleCols G x
  let E := pureEndDirs G x
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hH : H ⊆ exteriorDirs G y := by
    intro j hj
    have hh := Finset.mem_filter.mp hj
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hh.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pure_column_hit_spec G hcard x hx j hh.1 i hi).2⟩
  have hHr := Finset.card_le_card hH
  rw [exteriorDirs_card] at hHr
  have hEsub : E ⊆ Finset.univ.filter (fun i : Fin 9 => F y i ∈ G.E0) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have hE := Finset.card_le_card hEsub
  change E.card ≤ G.eps1 y at hE
  have hE1 := endpoint_mark_le_one p hp y
  change G.eps1 y ≤ 1 at hE1
  have hC := pure_double_cols_le_two p hp x hx
  change C.card ≤ 2 at hC
  have hs := pure_column_incidence p hp x hx
  change H.card + C.card + E.card = 6 at hs
  have hu := (pureOpposite_geometry G hcard x hx).2.2.1
  change G.yDeg y ≤ 6 at hu
  change 3 ≤ G.yDeg y ∧ G.yDeg y ≤ 6 ∧
    (G.yDeg y = 3 → E.card = 1 ∧ C.card = 2 ∧ H.card = 3)
  omega

#print axioms pure_diagonal_inside_Y
#print axioms pure_diagonal_row
#print axioms pure_column_incidence
#print axioms pure_target_counts


/-- Any given pair of distinct hits in a column determines its midpoint
    by the two diagonal path indices. -/
theorem pure_pair_midpoint (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x)
    (j a b : Fin 9) (hj : j ∈ snakeDirs (CubeSubgraph.ofSnake hp (by decide)) x)
    (ha : a ∈ pureColumnHits (CubeSubgraph.ofSnake hp (by decide)) x j)
    (hb : b ∈ pureColumnHits (CubeSubgraph.ofSnake hp (by decide)) x j) (hab : a ≠ b) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    let y := pureOpposite G x
    let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
    (ix (F y a)+3=ix (F x j) ∧ ix (F x j)+3=ix (F y b)) ∨
    (ix (F y b)+3=ix (F x j) ∧ ix (F x j)+3=ix (F y a)) := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let y := pureOpposite G x
  let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
  have haI := (Finset.mem_filter.mp ha).1
  have hbI := (Finset.mem_filter.mp hb).1
  obtain ⟨c,hac,hbc,hD⟩ := pure_dirs_pair_complete G x hx.2.1 a b haI hbI hab
  have hcI : c ∈ exteriorDirs G x := by rw [hD]; simp
  have hnot : j ∉ exteriorDirs G x :=
    fun hh => (Finset.disjoint_left.mp (directional_partition G x).1) hj hh
  have hja : j ≠ a := fun h => hnot (h.symm ▸ haI)
  have hjb : j ≠ b := fun h => hnot (h.symm ▸ hbI)
  have hjc : j ≠ c := fun h => hnot (h.symm ▸ hcI)
  have hda : F y a = F (F x b) c := pureOpposite_diagonal G x a b c hab hac hbc hD
  have hDba : exteriorDirs G x = {b,a,c} := by
    rw [hD]; ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hdb : F y b = F (F x a) c := pureOpposite_diagonal G x b a c hab.symm hbc hac hDba
  have hha := (Finset.mem_filter.mp ha).2
  have hhb := (Finset.mem_filter.mp hb).2
  change F (F y a) j ∈ G.S at hha
  change F (F y b) j ∈ G.S at hhb
  rw [hda] at hha
  rw [hdb] at hhb
  change (ix (F y a)+3=ix (F x j) ∧ ix (F x j)+3=ix (F y b)) ∨
    (ix (F y b)+3=ix (F x j) ∧ ix (F x j)+3=ix (F y a))
  rw [hda,hdb]
  exact pure_double_column_path p hp x a b c j hab hac hbc hja hjb hjc hx hD hha hhb

/-- If the opposite has degree three, its unique endpoint diagonal must
    occur in some double column. Otherwise both double columns have
    identical diagonal endpoints and hence the same midpoint index. -/
theorem pure_endpoint_hits_double (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x)
    (hr : (CubeSubgraph.ofSnake hp (by decide)).yDeg
      (pureOpposite (CubeSubgraph.ofSnake hp (by decide)) x) = 3)
    (e : Fin 9) (he : e ∈ pureEndDirs (CubeSubgraph.ofSnake hp (by decide)) x) :
    ∃ j ∈ pureDoubleCols (CubeSubgraph.ofSnake hp (by decide)) x,
      e ∈ pureColumnHits (CubeSubgraph.ofSnake hp (by decide)) x j := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let I := exteriorDirs G x
  let C := pureDoubleCols G x
  let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
  have heI : e ∈ I := (Finset.mem_filter.mp he).1
  have hI : I.card = 3 := (exteriorDirs_card G x).trans hx.2.1
  have hc : C.card = 2 := ((pure_target_counts p hp x hx).2.2 hr).2.1
  obtain ⟨j,k,hjk,hC⟩ := Finset.card_eq_two.mp hc
  have hj : j ∈ C := by rw [hC]; simp
  have hk : k ∈ C := by rw [hC]; simp
  by_contra hn
  have hrow : ∀ l ∈ C, pureColumnHits G x l = I.erase e := by
    intro l hl
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hn ⟨l,hl,h ▸ hi⟩,(Finset.mem_filter.mp hi).1⟩
    · rw [Finset.card_erase_of_mem heI,hI,(Finset.mem_filter.mp hl).2]
  obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hj).2
  have ha : a ∈ pureColumnHits G x j := by rw [hAB]; simp
  have hb : b ∈ pureColumnHits G x j := by rw [hAB]; simp
  have heq : pureColumnHits G x j = pureColumnHits G x k := (hrow j hj).trans (hrow k hk).symm
  have ha' : a ∈ pureColumnHits G x k := heq ▸ ha
  have hb' : b ∈ pureColumnHits G x k := heq ▸ hb
  have hjS := (Finset.mem_filter.mp hj).1
  have hkS := (Finset.mem_filter.mp hk).1
  have h1 := pure_pair_midpoint p hp x hx j a b hjS ha hb hab
  have h2 := pure_pair_midpoint p hp x hx k a b hkS ha' hb' hab
  have hmid : ix (F x j) = ix (F x k) := by
    change (ix (F (pureOpposite G x) a)+3=ix (F x j) ∧ ix (F x j)+3=ix (F (pureOpposite G x) b)) ∨
      (ix (F (pureOpposite G x) b)+3=ix (F x j) ∧ ix (F x j)+3=ix (F (pureOpposite G x) a)) at h1
    change (ix (F (pureOpposite G x) a)+3=ix (F x k) ∧ ix (F x k)+3=ix (F (pureOpposite G x) b)) ∨
      (ix (F (pureOpposite G x) b)+3=ix (F x k) ∧ ix (F x k)+3=ix (F (pureOpposite G x) a)) at h2
    omega
  have hsame : F x j = F x k := by
    by_contra hne
    exact prefixIndex_ne p hp _ _ (Finset.mem_filter.mp hjS).2 (Finset.mem_filter.mp hkS).2 hne hmid
  exact hjk (flip_inj_coord hsame)

/-- The recovery relation uses only the endpoint and the second and
    third steps from it, so each endpoint can recover at most one source. -/
def RecoveredAt (p : Fin 242 → Fin 9 → Bool) (e x : Fin 9 → Bool) : Prop :=
  ∃ b c : Fin 9, x = F (F e c) b ∧
    ((e = p 0 ∧ F (p 1) c = p 2 ∧ F (p 2) b = p 3) ∨
      (e = p 241 ∧ F (p 240) c = p 239 ∧ F (p 239) b = p 238))

theorem recoveredAt_unique (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (e x z : Fin 9 → Bool)
    (hx : RecoveredAt p e x) (hz : RecoveredAt p e z) : x = z := by
  obtain ⟨b,c,hx,hL | hR⟩ := hx
  · obtain ⟨b',c',hz,hL' | hR'⟩ := hz
    · have hc := flip_inj_coord (hL.2.1.trans hL'.2.1.symm)
      have hb := flip_inj_coord (hL.2.2.trans hL'.2.2.symm)
      rw [hx,hz,hc,hb]
    · have he := hp.1 (hL.1.symm.trans hR'.1)
      exact ((by decide : (0 : Fin 242) ≠ 241) he).elim
  · obtain ⟨b',c',hz,hL' | hR'⟩ := hz
    · have he := hp.1 (hL'.1.symm.trans hR.1)
      exact ((by decide : (0 : Fin 242) ≠ 241) he).elim
    · have hc := flip_inj_coord (hR.2.1.trans hR'.2.1.symm)
      have hb := flip_inj_coord (hR.2.2.trans hR'.2.2.symm)
      rw [hx,hz,hc,hb]

#print axioms pure_pair_midpoint
#print axioms pure_endpoint_hits_double
#print axioms recoveredAt_unique


theorem prefixIndex_vertex (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (v : Fin 9 → Bool)
    (hv : v ∈ (CubeSubgraph.ofSnake hp (by decide)).S) (i : Fin 242)
    (hi : (prefixIndex p v).val = i.val) : v = p i := by
  rw [← prefixIndex_spec p hp v hv,show prefixIndex p v = i from Fin.ext hi]

/-- A degree-three target supplies an endpoint that recovers its source
    from the second and third steps of the unique snake path. -/
theorem pure_exception_recovery (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool)
    (hx : PureSource (CubeSubgraph.ofSnake hp (by decide)) x)
    (hr : (CubeSubgraph.ofSnake hp (by decide)).yDeg
      (pureOpposite (CubeSubgraph.ofSnake hp (by decide)) x) = 3) :
    ∃ e ∈ (CubeSubgraph.ofSnake hp (by decide)).E0, RecoveredAt p e x := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let y := pureOpposite G x
  let ix := fun v : Fin 9 → Bool => (prefixIndex p v).val
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hE := ((pure_target_counts p hp x hx).2.2 hr).1
  change (pureEndDirs G x).card = 1 at hE
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (pureEndDirs G x).card by omega)
  have haI := (Finset.mem_filter.mp ha).1
  have haE := (Finset.mem_filter.mp ha).2
  obtain ⟨j,hj,haH⟩ := pure_endpoint_hits_double p hp x hx hr a ha
  have hjS := (Finset.mem_filter.mp hj).1
  have hj2 := (Finset.mem_filter.mp hj).2
  have h1 : ((pureColumnHits G x j).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem haH,hj2]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < ((pureColumnHits G x j).erase a).card by omega)
  have hab := (Finset.mem_erase.mp hb).1.symm
  have hbH := (Finset.mem_erase.mp hb).2
  have hbI := (Finset.mem_filter.mp hbH).1
  obtain ⟨c,hac,hbc,hD⟩ := pure_dirs_pair_complete G x hx.2.1 a b haI hbI hab
  have hcI : c ∈ exteriorDirs G x := by rw [hD]; simp
  have hnot : j ∉ exteriorDirs G x :=
    fun hh => (Finset.disjoint_left.mp (directional_partition G x).1) hjS hh
  have hja : j ≠ a := fun h => hnot (h.symm ▸ haI)
  have hjb : j ≠ b := fun h => hnot (h.symm ▸ hbI)
  have hjc : j ≠ c := fun h => hnot (h.symm ▸ hcI)
  let u := F (F x b) c
  let v := F (F x a) c
  let m := F x j
  let u1 := F u j
  let u2 := F m b
  let v1 := F v j
  let v2 := F m a
  have hda : F y a = u := pureOpposite_diagonal G x a b c hab hac hbc hD
  have hDba : exteriorDirs G x = {b,a,c} := by
    rw [hD]; ext i; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have hdb : F y b = v := pureOpposite_diagonal G x b a c hab.symm hbc hac hDba
  have hha := (Finset.mem_filter.mp haH).2
  have hhb := (Finset.mem_filter.mp hbH).2
  change F (F y a) j ∈ G.S at hha
  change F (F y b) j ∈ G.S at hhb
  rw [hda] at hha
  rw [hdb] at hhb
  have huE : u ∈ G.E0 := by rwa [← hda]
  have huS := G.E0_sub huE
  have hu1S : u1 ∈ G.S := hha
  have hu2S : u2 ∈ G.S := (pure_column_hit_spec G hcard x hx j hjS b hbH).1
  have hmS : m ∈ G.S := (Finset.mem_filter.mp hjS).2
  have hpath := pure_double_column_path_full p hp x a b c j hab hac hbc hja hjb hjc hx hD hha hhb
  change (ix u+1=ix u1 ∧ ix u1+1=ix u2 ∧ ix u2+1=ix m ∧
      ix m+1=ix v2 ∧ ix v2+1=ix v1 ∧ ix v1+1=ix v) ∨
    (ix u1+1=ix u ∧ ix u2+1=ix u1 ∧ ix m+1=ix u2 ∧
      ix v2+1=ix m ∧ ix v1+1=ix v2 ∧ ix v+1=ix v1) at hpath
  have hu12 : u1 = F u2 c := by
    change F (F (F x b) c) j = F (F (F x j) b) c
    rw [flip_comm x j b,flip_comm (F x b) j c]
  have hstep2 : F u1 c = u2 := by rw [hu12,flip_self]
  have hstep3 : F u2 b = m := flip_self m b
  have hrec : x = F (F u c) b := by
    symm
    change F (F (F (F x b) c) c) b = x
    rw [flip_self,flip_self]
  refine ⟨u,huE,b,c,hrec,?_⟩
  have hEeq : G.E0 = {p (0 : Fin 242),p (241 : Fin 242)} :=
    CubeSubgraph.ofSnake_E0 hp (by decide)
  rw [hEeq] at huE
  simp only [Finset.mem_insert,Finset.mem_singleton] at huE
  rcases huE with h0 | h241
  · have hi0 : ix u = 0 := congrArg Fin.val
      (hp.1 ((prefixIndex_spec p hp u huS).trans h0))
    have h1 : u1 = p 1 := prefixIndex_vertex p hp u1 hu1S 1 (by change ix u1 = 1; omega)
    have h2 : u2 = p 2 := prefixIndex_vertex p hp u2 hu2S 2 (by change ix u2 = 2; omega)
    have h3 : m = p 3 := prefixIndex_vertex p hp m hmS 3 (by change ix m = 3; omega)
    rw [h1,h2] at hstep2
    rw [h2,h3] at hstep3
    exact Or.inl ⟨h0,hstep2,hstep3⟩
  · have hi241 : ix u = 241 := congrArg Fin.val
      (hp.1 ((prefixIndex_spec p hp u huS).trans h241))
    have hbound : ix u1 < 242 := (prefixIndex p u1).isLt
    have h1 : u1 = p 240 := prefixIndex_vertex p hp u1 hu1S 240 (by change ix u1 = 240; omega)
    have h2 : u2 = p 239 := prefixIndex_vertex p hp u2 hu2S 239 (by change ix u2 = 239; omega)
    have h3 : m = p 238 := prefixIndex_vertex p hp m hmS 238 (by change ix m = 238; omega)
    rw [h1,h2] at hstep2
    rw [h2,h3] at hstep3
    exact Or.inr ⟨h241,hstep2,hstep3⟩

/-- Global injection of the exceptional sources into the two endpoints. -/
theorem pure_exception_card (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    ((G.Y.filter (fun x => PureSource G x ∧ G.yDeg (pureOpposite G x) = 3)).card) ≤ 2 := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let E := G.Y.filter (fun x => PureSource G x ∧ G.yDeg (pureOpposite G x) = 3)
  have hrec : ∀ x ∈ E, ∃ e ∈ G.E0, RecoveredAt p e x := by
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    exact pure_exception_recovery p hp x hh.1 hh.2
  let f (x : Fin 9 → Bool) := if h : x ∈ E then Classical.choose (hrec x h) else p 0
  have hspec : ∀ x ∈ E, f x ∈ G.E0 ∧ RecoveredAt p (f x) x := by
    intro x hx
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (hrec x hx)
  have hinj : Set.InjOn f ↑E := by
    intro x hx z hz he
    have hz' := (hspec z hz).2
    rw [← he] at hz'
    exact recoveredAt_unique p hp (f x) x z (hspec x hx).2 hz'
  have hc := Finset.card_le_card_of_injOn f (fun x hx => (hspec x hx).1) hinj
  have hEeq : G.E0 = {p (0 : Fin 242),p (241 : Fin 242)} :=
    CubeSubgraph.ofSnake_E0 hp (by decide)
  rw [hEeq] at hc
  have hne : p (0 : Fin 242) ≠ p (241 : Fin 242) :=
    fun hh => (by decide : (0 : Fin 242) ≠ 241) (hp.1 hh)
  rw [Finset.card_pair hne] at hc
  exact hc

#print axioms pure_exception_recovery
#print axioms pure_exception_card


@[expose] def closureBudget (m : Int) : Int :=
  if m == 3 then 1 else if m == 4 then 2 else if m == 5 then 5 else 0

@[expose] noncomputable def actualClosureCap (G : CubeSubgraph 9) (y : Fin 9 → Bool) : Int :=
  let r := G.yDeg y
  let q := (G.rCount y : Int)
  let m := if q == 0 then 9-(r : Int) else max 0 (8-(r : Int)-q)
  if decide (r ≥ 4) && decide (r ≤ 6) then closureBudget m else 0

theorem closureBudget_nonneg (m : Int) : 0 ≤ closureBudget m := by
  unfold closureBudget
  split <;> omega

theorem actualClosureCap_nonneg (G : CubeSubgraph 9) (y : Fin 9 → Bool) :
    0 ≤ actualClosureCap G y := by
  unfold actualClosureCap
  dsimp only
  split
  · exact closureBudget_nonneg _
  · omega

/-- The small triple budget is monotone on the only relevant range. -/
theorem closureBudget_mono (d m : Int) (hd : 0 ≤ d) (hdm : d ≤ m) (hm : m ≤ 5) :
    closureBudget d ≤ closureBudget m := by
  have hd5 : d ≤ 5 := by omega
  have hm0 : 0 ≤ m := by omega
  interval_cases d <;> interval_cases m <;> norm_num [closureBudget] at *

/-- Regular source fibres satisfy the actual (r,q)-dependent budget. -/
theorem pure_regular_fibre_bound (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (y : Fin 9 → Bool) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    let R := G.Y.filter (fun x => PureSource G x ∧ 4 ≤ G.yDeg (pureOpposite G x))
    (((R.filter (fun x => pureOpposite G x = y)).card) : Int) ≤ actualClosureCap G y := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let R := G.Y.filter (fun x => PureSource G x ∧ 4 ≤ G.yDeg (pureOpposite G x))
  let V := R.filter (fun x => pureOpposite G x = y)
  let O := G.Y.filter (fun x => PureSource G x ∧ pureOpposite G x = y)
  let D := snakeDirs G y \ activeDirs G y
  let q := (G.rCount y : Int)
  let m := if q == 0 then 9-(G.yDeg y : Int) else max 0 (8-(G.yDeg y : Int)-q)
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  change (V.card : Int) ≤ actualClosureCap G y
  by_cases hr : 4 ≤ G.yDeg y ∧ G.yDeg y ≤ 6
  · have hvsub : V ⊆ O := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      have h' := Finset.mem_filter.mp h.1
      exact Finset.mem_filter.mpr ⟨h'.1,h'.2.1,h.2⟩
    have hvo : (V.card : Int) ≤ O.card := by exact_mod_cast Finset.card_le_card hvsub
    have hsmall := pure_fibre_card G hcard y hr.1
    change O.card ≤ if D.card = 3 then 1 else if D.card = 4 then 2
      else if D.card = 5 then 5 else 0 at hsmall
    have hcap : (O.card : Int) ≤ closureBudget (D.card : Int) := by
      have e3 : ((D.card : Int) = 3) ↔ D.card = 3 := by norm_cast
      have e4 : ((D.card : Int) = 4) ↔ D.card = 4 := by norm_cast
      have e5 : ((D.card : Int) = 5) ↔ D.card = 5 := by norm_cast
      simp only [closureBudget,beq_iff_eq,e3,e4,e5]
      by_cases h3 : D.card = 3
      · simp only [h3,if_true] at hsmall ⊢
        exact_mod_cast hsmall
      · by_cases h4 : D.card = 4
        · simp only [h3,h4,if_false,if_true] at hsmall ⊢
          exact_mod_cast hsmall
        · by_cases h5 : D.card = 5
          · simp only [h3,h4,h5,if_false,if_true] at hsmall ⊢
            exact_mod_cast hsmall
          · simp only [h3,h4,h5,if_false] at hsmall ⊢
            exact_mod_cast hsmall
    have hdm : (D.card : Int) ≤ m := isolated_direction_cap p hp y
    have hm5 : m ≤ 5 := by
      have hr4 := hr.1
      have hq : 0 ≤ q := by dsimp [q]; omega
      dsimp [m]
      split <;> omega
    have hmono := closureBudget_mono (D.card : Int) m (by omega) hdm hm5
    have hEq : actualClosureCap G y = closureBudget m := by
      simp [actualClosureCap,m,q,hr.1,hr.2]
    rw [hEq]
    exact hvo.trans (hcap.trans hmono)
  · have hzero : V.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := Finset.mem_filter.mp hx
      have h' := Finset.mem_filter.mp h.1
      have hh := (pureOpposite_geometry G hcard x h'.2.1).2.2.1
      rw [h.2] at hh
      have h4 := h'.2.2
      rw [h.2] at h4
      exact hr ⟨h4,hh⟩
    rw [hzero]
    exact actualClosureCap_nonneg G y

/-- Actual global three-face closure. Every pure source is transported
    exactly once to a regular target or to a uniquely recovering endpoint.
    This is the last of the six structural inequalities in S009. -/
theorem actualClosure_sum (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) :
    let G := CubeSubgraph.ofSnake hp (by decide)
    (∑ x ∈ G.Y, actualClosure G x) ≤ 2 := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  let P := G.Y.filter (PureSource G)
  let R := G.Y.filter (fun x => PureSource G x ∧ 4 ≤ G.yDeg (pureOpposite G x))
  let E := G.Y.filter (fun x => PureSource G x ∧ G.yDeg (pureOpposite G x) = 3)
  let f := pureOpposite G
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hdis : Disjoint R E := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    have h4 := (Finset.mem_filter.mp hx).2.2
    have h3 := (Finset.mem_filter.mp he).2.2
    omega
  have hunion : R ∪ E = P := by
    ext x
    simp only [R,E,P,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hY,hP,_⟩ | ⟨hY,hP,_⟩)
      · exact ⟨hY,hP⟩
      · exact ⟨hY,hP⟩
    · rintro ⟨hY,hP⟩
      have hr := (pure_target_counts p hp x hP).1
      change 3 ≤ G.yDeg (f x) at hr
      by_cases h4 : 4 ≤ G.yDeg (f x)
      · exact Or.inl ⟨hY,hP,h4⟩
      · exact Or.inr ⟨hY,hP,by change G.yDeg (f x) = 3; omega⟩
  have hsplit : P.card = R.card + E.card := by
    rw [← hunion,Finset.card_union_of_disjoint hdis]
  have hE : E.card ≤ 2 := pure_exception_card p hp
  have hmap : ∀ x ∈ R, f x ∈ G.Y := by
    intro x hx
    exact (pureOpposite_geometry G hcard x (Finset.mem_filter.mp hx).2.1).1
  have htr : (∑ y ∈ G.Y, ((R.filter (fun x => f x = y)).card : Int)) = R.card :=
    finite_transport_card R G.Y f hmap
  have hcap : (∑ y ∈ G.Y, ((R.filter (fun x => f x = y)).card : Int)) ≤
      ∑ y ∈ G.Y, actualClosureCap G y := by
    apply Finset.sum_le_sum
    intro y _
    have hb := pure_regular_fibre_bound p hp y
    change ((R.filter (fun x => f x = y)).card : Int) ≤ actualClosureCap G y at hb
    exact hb
  rw [htr] at hcap
  have hpoint : ∀ x ∈ G.Y, actualClosure G x =
      (if PureSource G x then (1 : Int) else 0) - actualClosureCap G x := by
    intro x hx
    simp [actualClosure,actualClosureCap,closureBudget,PureSource,hx,flag,
      Bool.and_eq_true,beq_iff_eq,and_assoc]
  change (∑ x ∈ G.Y, actualClosure G x) ≤ 2
  rw [Finset.sum_congr rfl hpoint,Finset.sum_sub_distrib,incidence_indicator]
  change (P.card : Int) - (∑ y ∈ G.Y, actualClosureCap G y) ≤ 2
  omega

#print axioms pure_regular_fibre_bound
#print axioms actualClosure_sum

end Snake240
