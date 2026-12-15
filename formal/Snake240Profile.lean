module

public import Snake240Moment
public import Snake240Sum
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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
end Snake240
