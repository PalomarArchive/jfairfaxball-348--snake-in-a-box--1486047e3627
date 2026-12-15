module

public import Snake240Arithmetic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

public section
namespace Snake240
open Finset

/-- Antisymmetric weights cancel on every finite symmetric adjacency relation.
    This is independent of the geometry and uses ordered adjacent pairs. -/
theorem sum_edge_cancel {α : Type*} (T : Finset α) (adj : α → α → Prop)
    [DecidableRel adj] (d : α → Nat) (hsym : ∀ x y, adj x y ↔ adj y x) :
    (∑ x ∈ T, ∑ y ∈ T, if adj x y then edge (d x) (d y) else 0) = 0 := by
  let w : α → α → Int := fun x y => if adj x y then edge (d x) (d y) else 0
  have hswap : (∑ x ∈ T, ∑ y ∈ T, w x y) =
      ∑ x ∈ T, ∑ y ∈ T, w y x := Finset.sum_comm
  have hzero : (∑ x ∈ T, ∑ y ∈ T, (w x y + w y x)) = 0 := by
    calc
      _ = ∑ x ∈ T, ∑ y ∈ T, (0 : Int) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : adj x y
        · have h' := (hsym x y).mp h
          simpa [w, h, h'] using edge_antisymmetric (d x) (d y)
        · have h' : ¬ adj y x := fun h' => h ((hsym x y).mpr h')
          simp [w, h, h']
      _ = _ := by simp
  simp only [Finset.sum_add_distrib] at hzero
  change (∑ x ∈ T, ∑ y ∈ T, w x y) = 0
  omega

/-- Summation of the S009 local dual. Hypotheses are explicit geometric
    obligations, not axioms and not a proof of the headline. -/
theorem sum_dual {α : Type*} (T : Finset α)
    (r e q M cl w A g1 g2 g3 g4 g5 i26 i32 i39 i75 i83 : α → Int)
    (hc : T.card = 270)
    (hr : ∑ x ∈ T, r x = 734) (he : ∑ x ∈ T, e x = 16)
    (hq : ∑ x ∈ T, q x = 240) (hm : ∑ x ∈ T, M x = 172)
    (hcl : ∑ x ∈ T, cl x ≤ 2) (hw : ∑ x ∈ T, w x = 0)
    (hA : ∑ x ∈ T, A x ≤ 2)
    (h1 : ∑ x ∈ T, g1 x ≤ 0) (h2 : ∑ x ∈ T, g2 x ≤ 0)
    (h3 : ∑ x ∈ T, g3 x ≤ 0) (h4 : ∑ x ∈ T, g4 x ≤ 0)
    (h5 : ∑ x ∈ T, g5 x ≤ 0)
    (h26 : ∑ x ∈ T, i26 x ≤ 0) (h32 : ∑ x ∈ T, i32 x ≤ 0)
    (h39 : ∑ x ∈ T, i39 x ≤ 0) (h75 : ∑ x ∈ T, i75 x ≤ 0)
    (h83 : ∑ x ∈ T, i83 x ≤ 0)
    (hloc : ∀ x ∈ T, 6628 - 2136*r x - 1178*e x - 906*q x + 136*M x + w x -
      280*g1 x - 272*g2 x - 265*g3 x - 70*g4 x - 1450*A x - 323*g5 x -
      408*i26 x - 160*i32 x - 86*i39 x - 33*i75 x - 370*i83 x ≤ 220*cl x) : False := by
  have h := Finset.sum_le_sum hloc
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at h
  norm_num [hc, hr, he, hq, hm, hw] at h
  omega

#print axioms sum_edge_cancel
#print axioms sum_dual
end Snake240
