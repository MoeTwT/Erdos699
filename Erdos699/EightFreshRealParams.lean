module

public import Erdos699.EightFreshArchParams
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact geometric and decay conditions for the equal-multiplicity bound
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.FreshArch

set_option maxHeartbeats 1200000

theorem q_injective : Function.Injective q := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q] at h

theorem rho_product (i j : Fin 3) (h : i ≠ j) :
    (q j - q i)^2 = ρ i * ρ j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q, ρ]

theorem rho_pos (i : Fin 3) : 0 < ρ i := by
  fin_cases i <;> norm_num [ρ]

theorem line_q_pos (i : Fin 3) : 0 < q i := by
  fin_cases i <;> norm_num [q]

theorem line_r_pos (i : Fin 3) : 0 < r i := by
  fin_cases i <;> norm_num [r]

theorem line_qr_bound (i : Fin 3) : (1 + q i)^2 + (r i)^2 ≤ 121 := by
  fin_cases i <;> norm_num [q,r]

theorem line_gap (i j : Fin 3) (h : i ≠ j) :
    (r i)^2 + (r j)^2 ≤ (q i - q j)^2 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,r]

theorem line_pole_gap (i : Fin 3) (u : Fin 4) : r i ≤ |q i - pole u| := by
  fin_cases i <;> fin_cases u <;> norm_num [q,r,pole]

theorem line_order (R : ℕ) (i : Fin 3) : 250 * R ≤ L R i := by
  refine Nat.mul_le_mul_right R ?_
  fin_cases i <;> decide

private theorem line_base (i : Fin 3) :
    2 * ((A i : ℝ) + 250) ≤
      2500 * (r i / (q i - pole 0))^2 + 2500 * (r i / (q i - pole 1))^2 +
      2500 * (r i / (q i - pole 2))^2 + 2500 * (r i / (q i - pole 3))^2 := by
  fin_cases i <;> norm_num [A, q, r, pole]

theorem line_decay {R : ℕ} {m : Fin 4 → ℕ}
    (h0 : m 0 = 2500*R) (h1 : m 1 = 2500*R) (h2 : m 2 = 2500*R) (h3 : m 3 = 2500*R)
    (i : Fin 3) :
    2 * ((L R i + 250*R : ℕ) : ℝ) ≤ ∑ u, (m u : ℝ) * (r i/(q i-pole u))^2 := by
  rw [L, Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  have hh := mul_le_mul_of_nonneg_right (line_base i) (Nat.cast_nonneg R)
  linarith only [hh]

end Erdos699.Peaks.Eight.FourPoint.FreshArch
