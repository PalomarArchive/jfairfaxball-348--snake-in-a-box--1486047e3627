module

public import Mathlib.InformationTheory.Hamming

public section

/-!
# Upper bound for snakes in the nine-dimensional cube

A snake is a sequence of distinct Boolean vectors of length nine, with Hamming
distance one exactly between consecutive entries. Length counts edges, not
vertices. The claim excludes every snake with at least 241 edges.
This file is the statement surface for Comparator; its deliberate proof hole
is not part of the solution.
-/

/-- Every induced path in the nine-dimensional hypercube has at most 240 edges. -/
theorem Snake240.snake_9_upper (L : ℕ) (p : Fin (L + 1) → Fin 9 → Bool)
    (hinj : Function.Injective p)
    (hadj : ∀ i j : Fin (L + 1),
      hammingDist (p i) (p j) = 1 ↔
        (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) :
    L ≤ 240 := by
  sorry
