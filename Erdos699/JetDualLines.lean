module

public import Erdos699.JetGrid

/-!
# A weight bound for every line on the triangular grid

Two distinct grid points on a line give a determinant test involving only
natural numbers. This reduces the estimate over a characteristic-zero field
to a finite check on the grid. Lines meeting at most one point are immediate.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid

/-- Point weights in row order. -/
def witness : Fin 36 → ℕ :=
  ![1226, 594, 594, 0, 132, 0, 602, 801, 801, 602, 384, 657, 724, 657, 384,
    0, 0, 141, 141, 0, 0, 0, 391, 650, 724, 650, 391, 0,
    0, 231, 490, 682, 682, 490, 231, 0]

private def mass (p q i : Fin 36) : ℕ :=
  if x i * y p + x p * y q + x q * y i = x i * y q + x p * y i + x q * y p
  then witness i else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem pair_bound : ∀ p q : Fin 36, p < q → (∑ i, mass p q i) ≤ 2806 := by
  decide +kernel

private theorem single_bound : ∀ i : Fin 36, witness i ≤ 2806 := by decide

variable {K : Type*} [Field K] [CharZero K]

private theorem collinear (a b c : K) (hab : a ≠ 0 ∨ b ≠ 0) (p q i : Fin 36)
    (hp : a * (x p : K) + b * (y p : K) = c)
    (hq : a * (x q : K) + b * (y q : K) = c)
    (hi : a * (x i : K) + b * (y i : K) = c) :
    x i * y p + x p * y q + x q * y i = x i * y q + x p * y i + x q * y p := by
  apply Nat.cast_injective (R := K)
  push_cast
  rcases hab with ha | hb
  · apply mul_left_cancel₀ ha
    linear_combination ((y p : K) - y q) * hi + ((y q : K) - y i) * hp +
      ((y i : K) - y p) * hq
  · apply mul_left_cancel₀ hb
    linear_combination ((x q : K) - x p) * hi + ((x i : K) - x q) * hp +
      ((x p : K) - x i) * hq

/-- Every affine line carries witness mass at most 2806. -/
theorem witness_line [DecidableEq K] (a b c : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (∑ i : Fin 36, if a * (x i : K) + b * (y i : K) = c then witness i else 0) ≤ 2806 := by
  let P (i : Fin 36) := a * (x i : K) + b * (y i : K) = c
  by_cases htwo : ∃ p q, p < q ∧ P p ∧ P q
  · obtain ⟨p, q, hpq, hp, hq⟩ := htwo
    refine le_trans (Finset.sum_le_sum ?_) (pair_bound p q hpq)
    intro i _
    by_cases hi : P i
    · rw [ite_eq_left hi, mass, ite_eq_left (collinear a b c hab p q i hp hq hi)]
    · rw [ite_eq_right hi]
      exact Nat.zero_le _
  by_cases hone : ∃ p, P p
  · obtain ⟨p, hp⟩ := hone
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · rw [ite_eq_left hp]
      exact single_bound p
    · intro q _ hqp
      apply ite_eq_right
      intro hq
      rcases lt_or_gt_of_ne hqp with h | h
      · exact htwo ⟨q, p, h, hq, hp⟩
      · exact htwo ⟨p, q, h, hp, hq⟩
  apply le_trans _ (Nat.zero_le 2806)
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun hi => hone ⟨i, hi⟩)

end Erdos699.JetCover.Grid
