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

/-- Opposite parity of the two endpoints of a 241-edge prefix.
    Uses the unchanged upstream parityVec_flip lemma (MIT). -/
theorem endpoint_parity (p : Fin 242 → Fin 9 → Bool) (hp : IsSnake (L := 241) p) :
    parityVec (p 241) = !parityVec (p 0) := by
  let ix (j : Nat) : Fin 242 := ⟨min j 241, by omega⟩
  have hix : ∀ j ≤ 241, (ix j).val = j := fun j hj => Nat.min_eq_left hj
  have hstep : ∀ j < 241, parityVec (p (ix (j+1))) = !parityVec (p (ix j)) := by
    intro j hj
    have ha : Adj (p (ix j)) (p (ix (j+1))) := by
      apply (hp.2 _ _).mpr
      left
      rw [hix j (by omega), hix (j+1) (by omega)]
    obtain ⟨i, hi⟩ := adj_iff_exists_flip.mp ha
    rw [hi, parityVec_flip]
  have heven : ∀ j ≤ 120, parityVec (p (ix (2*j))) = parityVec (p (ix 0)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [show 2*(k+1) = (2*k+1)+1 by omega, hstep _ (by omega),
        hstep _ (by omega), Bool.not_not, ih (by omega)]
  have hlast := hstep 240 (by omega)
  have h120 := heven 120 (by omega)
  change parityVec (p 241) = !parityVec (p 240) at hlast
  change parityVec (p 240) = parityVec (p 0) at h120
  rw [hlast, h120]

/-- No vertex can be adjacent to both endpoints of this odd-length snake. -/
theorem endpoint_mark_le_one (p : Fin 242 → Fin 9 → Bool)
    (hp : IsSnake (L := 241) p) (x : Fin 9 → Bool) :
    (CubeSubgraph.ofSnake hp (by decide)).eps1 x ≤ 1 := by
  classical
  let G := CubeSubgraph.ofSnake hp (by decide)
  change (Finset.univ.filter fun i : Fin 9 =>
    LeapsInBounds.Proofs.HypercubeShell.flip x i ∈ G.E0).card ≤ 1
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hE : G.E0 = {p (0 : Fin 242), p (241 : Fin 242)} :=
    CubeSubgraph.ofSnake_E0 hp (by decide)
  rw [hE] at ha' hb'
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  have hs : parityVec (LeapsInBounds.Proofs.HypercubeShell.flip x a) =
      parityVec (LeapsInBounds.Proofs.HypercubeShell.flip x b) := by
    rw [parityVec_flip, parityVec_flip]
  have hpar := endpoint_parity p hp
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact flip_inj_coord (ha'.trans hb'.symm)
  · rw [ha', hb', hpar] at hs
    cases parityVec (p 0) <;> simp at hs
  · rw [ha', hb', hpar] at hs
    cases parityVec (p 0) <;> simp at hs
  · exact flip_inj_coord (ha'.trans hb'.symm)

/-- The upstream zero-shell theorem excludes isolated complement vertices. -/
theorem complement_degree_pos (G : CubeSubgraph 9) (hcard : G.S.card = 242)
    (hsnake : G.isSnake = true) (x : Fin 9 → Bool) (hx : x ∈ G.Y) :
    1 ≤ G.yDeg x := by
  have hz := G.yn_eq_zero (by decide : 3 ≤ 9) (by simp [hsnake, hcard])
  by_contra hn
  have hd := G.sDeg_add_yDeg x
  have hs : G.sDeg x = 9 := by omega
  have hm : x ∈ G.Ym 9 := by
    change x ∈ G.Y.filter (fun v => G.sDeg v = 9)
    exact Finset.mem_filter.mpr ⟨hx, hs⟩
  have hc : (G.Ym 9).card = 0 := hz
  have hp := Finset.card_pos.mpr ⟨x, hm⟩
  omega

#print axioms endpoint_parity
#print axioms endpoint_mark_le_one
#print axioms complement_degree_pos

end Snake240
