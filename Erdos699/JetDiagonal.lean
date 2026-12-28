module

public import Erdos699.JetGrid

/-!
# Adding the diagonal to the triangular grid

The first twelve indices retain their original order. The last index adds
the four grid points on the line of equal coordinates.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

/-- Incidence with the original twelve lines followed by the line `x = y`. -/
def hit13 (l : Fin 13) : Fin 36 → ℕ :=
  if h : l.val < 12 then hit ⟨l.val, h⟩ else fun i => if x i = y i then 1 else 0

theorem hit13_castSucc (l : Fin 12) : hit13 l.castSucc = hit l := by
  exact dite_eq_left l.isLt

theorem hit13_last (i : Fin 36) : hit13 12 i = if x i = y i then 1 else 0 := by
  rfl

theorem line13 (K : Type) [Field K] [CharZero K] (l : Fin 13) :
    ∃ (j k : Fin 2) (a b : K) (s : Finset (Fin 36)), j ≠ k ∧
      (∀ i, i ∈ s ↔ points K i j = a * points K i k + b) ∧
      (∀ i, hit13 l i = if i ∈ s then 1 else 0) := by
  by_cases h : l.val < 12
  · simpa only [hit13, dite_eq_left h] using line K ⟨l.val, h⟩
  · refine ⟨0, 1, 1, 0, Finset.univ.filter (fun i => x i = y i), by decide, ?_, ?_⟩
    · intro i
      simp [points]
    · intro i
      simp only [hit13, dite_eq_right h, Finset.mem_filter, Finset.mem_univ, true_and]

end Erdos699.JetCover.Grid
