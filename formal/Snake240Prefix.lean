module

public import Mathlib.InformationTheory.Hamming
import Lean

public section

namespace Snake240

/-- Excluding 242 vertices suffices to bound every induced path by 240 edges. -/
theorem upper_of_no242
    (h : ∀ p : Fin 242 → Fin 9 → Bool, Function.Injective p →
      (∀ i j : Fin 242, hammingDist (p i) (p j) = 1 ↔
        (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) → False)
    (L : ℕ) (p : Fin (L+1) → Fin 9 → Bool)
    (hinj : Function.Injective p)
    (hadj : ∀ i j : Fin (L+1), hammingDist (p i) (p j) = 1 ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) : L ≤ 240 := by
  by_contra hn
  have hlen : 242 ≤ L+1 := by omega
  let inc : Fin 242 → Fin (L+1) := fun i => ⟨i.val, by omega⟩
  have hinci : Function.Injective inc := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin (L+1) => x.val) hij
  apply h (p ∘ inc) (hinj.comp hinci)
  intro i j
  exact hadj (inc i) (inc j)

/-- A path's interior index has exactly two adjacent indices.  This is
    the first graph-to-counting bridge; it does not establish shell counts. -/
theorem interior_neighbors (L : ℕ) (p : Fin (L+1) → Fin 9 → Bool)
    (hadj : ∀ i j : Fin (L+1), hammingDist (p i) (p j) = 1 ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))
    (i : Fin (L+1)) (h0 : 0 < i.val) (hL : i.val < L) :
    ∃ j k : Fin (L+1), j ≠ k ∧
      ∀ m : Fin (L+1), hammingDist (p i) (p m) = 1 ↔ m = j ∨ m = k := by
  let j : Fin (L+1) := ⟨i.val-1, by omega⟩
  let k : Fin (L+1) := ⟨i.val+1, by omega⟩
  refine ⟨j, k, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change i.val-1 = i.val+1 at hv
    omega
  · intro m
    rw [hadj]
    constructor
    · intro h
      rcases h with h | h
      · right
        apply Fin.ext
        change m.val = i.val+1
        omega
      · left
        apply Fin.ext
        change m.val = i.val-1
        omega
    · intro h
      rcases h with h | h
      · right
        have hv := congrArg Fin.val h
        change m.val = i.val-1 at hv
        omega
      · left
        have hv := congrArg Fin.val h
        change m.val = i.val+1 at hv
        omega

#print axioms upper_of_no242
#print axioms interior_neighbors
end Snake240
