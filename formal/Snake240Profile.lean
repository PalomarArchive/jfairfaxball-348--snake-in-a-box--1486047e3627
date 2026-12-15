module

public import Snake240Moment
public import Snake240Sum
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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


end Snake240
