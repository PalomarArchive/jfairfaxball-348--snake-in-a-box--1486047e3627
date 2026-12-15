module

public import Snake240Shell
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Snake240
open LeapsInBounds.SnakeInTheBox
open LeapsInBounds.Proofs.HypercubeShell
open Finset

/-- Ordered empty-square corners, following the upstream eightF5 convention. -/
@[expose] def emptyPairs (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p =>
    p.1 ≠ p.2 ∧ LeapsInBounds.Proofs.HypercubeShell.flip x p.1 ∈ G.Y ∧ LeapsInBounds.Proofs.HypercubeShell.flip x p.2 ∈ G.Y ∧
      LeapsInBounds.Proofs.HypercubeShell.flip (LeapsInBounds.Proofs.HypercubeShell.flip x p.1) p.2 ∈ G.Y

@[expose] def squareCount (G : CubeSubgraph 9) (x : Fin 9 → Bool) : Nat :=
  (emptyPairs G x).card / 2

/-- Swap the two directions. This is the same fixed-point-free involution
    as upstream twoR_even, applied to empty squares rather than three-S squares. -/
theorem emptyPairs_partition_count (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    (emptyPairs G x).card = 2 * ((emptyPairs G x).filter fun p => p.1 < p.2).card := by
  let A := Finset.univ.filter fun p : Fin 9 × Fin 9 =>
    p.1 ≠ p.2 ∧ LeapsInBounds.Proofs.HypercubeShell.flip x p.1 ∈ G.Y ∧
      LeapsInBounds.Proofs.HypercubeShell.flip x p.2 ∈ G.Y ∧
      LeapsInBounds.Proofs.HypercubeShell.flip (LeapsInBounds.Proofs.HypercubeShell.flip x p.1) p.2 ∈ G.Y
  let A1 := A.filter fun p => p.1 < p.2
  let A2 := A.filter fun p => p.2 < p.1
  have hd : Disjoint A1 A2 := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hu : A1 ∪ A2 = A := by
    ext p
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := by
        exact (Finset.mem_filter.mp hp).2.1
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hc : A1.card = A2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [A1, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, by rw [flip_comm]; exact hp.1.2.2.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A1, A2, A, emptyPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, by rw [flip_comm]; exact hp.1.2.2.2⟩, hp.2⟩
  have hcard : A.card = A1.card + A1.card := by
    rw [← hu, Finset.card_union_of_disjoint hd, hc]
  change A.card = 2 * A1.card
  omega

/-- The square count counts each unordered direction pair exactly once. -/
theorem squareCount_eq_unordered (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    squareCount G x = ((emptyPairs G x).filter fun p => p.1 < p.2).card := by
  have h := emptyPairs_partition_count G x
  unfold squareCount
  omega

theorem two_mul_squareCount (G : CubeSubgraph 9) (x : Fin 9 → Bool) :
    2 * squareCount G x = (emptyPairs G x).card := by
  rw [squareCount_eq_unordered]
  exact (emptyPairs_partition_count G x).symm

theorem sum_squareCount (G : CubeSubgraph 9) :
    2 * (∑ x ∈ G.Y, squareCount G x) = G.eightF5 := by
  rw [Finset.mul_sum]
  unfold CubeSubgraph.eightF5
  exact Finset.sum_congr rfl (fun x _ => by simpa only [emptyPairs] using two_mul_squareCount G x)

theorem falling_shell (G : CubeSubgraph 9) :
    (∑ x ∈ G.Y, (G.sDeg x : Int) * ((G.sDeg x : Int)-1)) =
      ∑ m ∈ Finset.range 10, (m : Int) * ((m : Int)-1) * (G.ym m : Int) := by
  have h := G.sum_f_over_Y (fun m => m * (m-1))
  have hcast := congrArg (fun n : Nat => (n : Int)) h
  rw [Nat.cast_sum, Nat.cast_sum] at hcast
  calc
    _ = ∑ x ∈ G.Y, ((G.sDeg x * (G.sDeg x - 1) : Nat) : Int) := by
      apply Finset.sum_congr rfl
      intro x _
      cases hs : G.sDeg x with
      | zero => simp
      | succ k => simp [Nat.cast_mul, Nat.cast_add]
    _ = ∑ m ∈ Finset.range 10, ((m * (m-1) * G.ym m : Nat) : Int) := hcast
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      cases m with
      | zero => simp
      | succ k => simp [Nat.cast_mul, Nat.cast_add]

/-- Fifth pooled moment. Derived from upstream eightF5, not a new square identity. -/
theorem pooled_M (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (hy : G.Y.card = 270)
    (hs : ∑ x ∈ G.Y, G.sDeg x = 1696) :
    (∑ x ∈ G.Y, (((G.yDeg x : Int)-2)*((G.yDeg x : Int)-3) -
      (squareCount G x : Int))) = 172 := by
  have h8 := G.eightF5_identity (by decide : 3 ≤ 9) (by omega)
  rw [← falling_shell G] at h8
  norm_num [hcard, hsnake] at h8
  have ht := sum_squareCount G
  have ht' : (2 : Int) * (∑ x ∈ G.Y, (squareCount G x : Int)) =
      (G.eightF5 : Int) := by exact_mod_cast ht
  have hs' : (∑ x ∈ G.Y, (G.sDeg x : Int)) = 1696 := by exact_mod_cast hs
  have hterm : ∀ x ∈ G.Y,
      ((G.yDeg x : Int)-2)*((G.yDeg x : Int)-3) - (squareCount G x : Int) =
      (G.sDeg x : Int)*((G.sDeg x : Int)-1) - 12*(G.sDeg x : Int) + 42 -
        (squareCount G x : Int) := by
    intro x _
    have hd := G.sDeg_add_yDeg x
    have hd' : (G.yDeg x : Int) = 9 - (G.sDeg x : Int) := by omega
    rw [hd']
    ring
  calc
    _ = ∑ x ∈ G.Y, ((G.sDeg x : Int)*((G.sDeg x : Int)-1) -
        12*(G.sDeg x : Int) + 42 - (squareCount G x : Int)) :=
      Finset.sum_congr rfl hterm
    _ = 172 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      norm_num [hy, hs']
      omega

#print axioms emptyPairs_partition_count
#print axioms squareCount_eq_unordered
#print axioms two_mul_squareCount
#print axioms sum_squareCount
#print axioms falling_shell
#print axioms pooled_M
end Snake240
