module

public import Snake240Profile
public import Snake240AllDegrees
public import Snake240Prefix

public section
namespace Snake240
open LeapsInBounds.SnakeInTheBox
open LeapsInBounds.Proofs.HypercubeShell

/-- Unconditional solution candidate: all six structural sums come from
    actual snake geometry; the finite arithmetic is the S014 root batch. -/
theorem snake_9_upper (L : ℕ) (p : Fin (L + 1) → Fin 9 → Bool)
    (hinj : Function.Injective p)
    (hadj : ∀ i j : Fin (L + 1),
      hammingDist (p i) (p j) = 1 ↔
        (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) :
    L ≤ 240 := by
  apply upper_of_no242 _ L p hinj hadj
  intro q hqinj hqadj
  let hp : IsSnake (L := 241) q := ⟨hqinj,hqadj⟩
  let G := CubeSubgraph.ofSnake hp (by decide)
  have hc : G.S.card = 242 := CubeSubgraph.ofSnake_card hp (by decide)
  have hs : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp (by decide)
  obtain ⟨h1,h2,h3,h4⟩ := actualG1234_sum G hc hs
  have h5 := actualG5_sum G hc
  have hcl := actualClosure_sum q hp
  exact no242_of_structural_sums q hp rootBatch ⟨h1,h2,h3,h4,h5,hcl⟩

#print axioms snake_9_upper
end Snake240
