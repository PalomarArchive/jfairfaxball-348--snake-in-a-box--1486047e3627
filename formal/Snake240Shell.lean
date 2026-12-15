module

public import LeapsInBounds.Proofs.HypercubeF1Cuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean

public section
namespace Snake240

open LeapsInBounds.SnakeInTheBox
open LeapsInBounds.Proofs.HypercubeShell
open Finset

/-- S009 pooled first moments for a hypothetical 242-vertex induced path.
    The shell and endpoint incidence counts are upstream results; this
    specializes them to exactly the S009 interface. The M moment and
    new geometry are separate obligations. -/
theorem pooled_first_moments (p : Fin 242 → Fin 9 → Bool)
    (hinj : Function.Injective p)
    (hadj : ∀ i j : Fin 242, hammingDist (p i) (p j) = 1 ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) :
    let hp : IsSnake (L := 241) p := ⟨hinj, hadj⟩
    let G := CubeSubgraph.ofSnake hp (by decide)
    G.Y.card = 270 ∧
      (∑ x ∈ G.Y, G.yDeg x) = 734 ∧
      (∑ x ∈ G.Y, G.eps1 x) = 16 ∧
      (∑ x ∈ G.Y, G.rCount x) = 240 := by
  let hp : IsSnake (L := 241) p := ⟨hinj, hadj⟩
  let G := CubeSubgraph.ofSnake hp (by decide)
  change G.Y.card = 270 ∧
    (∑ x ∈ G.Y, G.yDeg x) = 734 ∧
    (∑ x ∈ G.Y, G.eps1 x) = 16 ∧
    (∑ x ∈ G.Y, G.rCount x) = 240
  have hcard : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hsnake : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp (by decide)
  have hsize := G.shell_sum
  rw [G.sum_ym_eq_card_Y, hcard] at hsize
  have hy : G.Y.card = 270 := by omega
  have hs := G.shell_deg1 (by decide : 2 ≤ 9)
  rw [← G.sum_f_over_Y (fun m => m), hcard, hsnake] at hs
  change (∑ x ∈ G.Y, G.sDeg x) = 1696 at hs
  have htot : (∑ x ∈ G.Y, (G.sDeg x + G.yDeg x)) = 9 * G.Y.card := by
    calc
      _ = ∑ _x ∈ G.Y, (9 : Nat) :=
        Finset.sum_congr rfl (fun x _ => G.sDeg_add_yDeg x)
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, hs, hy] at htot
  have hr : (∑ x ∈ G.Y, G.yDeg x) = 734 := by omega
  have he := G.sum_eps1_Y (by decide : 2 ≤ 9)
  rw [hsnake] at he
  change (∑ x ∈ G.Y, G.eps1 x) = 16 at he
  have hq := G.sum_twoR_Y (by omega)
  rw [hcard, hsnake] at hq
  change (∑ x ∈ G.Y, G.twoR x) = 480 at hq
  have hq' : (∑ x ∈ G.Y, 2 * G.rCount x) =
      (∑ x ∈ G.Y, G.twoR x) :=
    Finset.sum_congr rfl (fun x _ => G.two_mul_rCount x)
  rw [← Finset.mul_sum, hq] at hq'
  exact ⟨hy, hr, he, by omega⟩

#print axioms pooled_first_moments

end Snake240
