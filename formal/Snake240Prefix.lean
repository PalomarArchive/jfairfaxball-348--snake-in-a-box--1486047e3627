module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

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
    exact congrArg Fin.val hij
  apply h (p ∘ inc) (hinj.comp hinci)
  intro i j
  exact hadj (inc i) (inc j)

end Snake240
