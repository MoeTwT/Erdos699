module

public import Erdos699.EightFourVerticalPole
public import Erdos699.EightFourVerticalNorm
public import Erdos699.EightFourRealParams
public import Erdos699.EightFourMinor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Combining the three symmetric integrals

The weights telescope because the sum of the four residues vanishes.
The factor six combines three possible lines, paired heights and a
factor two of slack in the choice of one sample.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Polynomial Finset
set_option maxHeartbeats 2400000

def jumps (n : ℕ) : Fin 3 → ℝ := ![(n:ℝ)-1,1,2]

def balance (s : Fin 4 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j, s j * side (Arch.q i - Arch.pole j)

private theorem telescope (n : ℕ) (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) :
    2 * (∑ j, (values n j:ℂ) * s j) =
      -((n:ℂ)-1) * balance s 0 + balance s 1 + (-2) * balance s 2 := by
  rw [Fin.sum_univ_four] at hs
  norm_num [balance,side,values,Arch.q,Arch.pole,Fin.sum_univ_four]
  linear_combination (n:ℂ) * hs

theorem some_line {n : ℕ} (hn : 2 ≤ n) (s : Fin 4 → ℂ) (hs : ∑ j, s j = 0) :
    ∃ i, 2 * ‖∑ j, (values n j:ℂ) * s j‖ ≤ 3 * (jumps n i * ‖balance s i‖) := by
  have hc : 0 ≤ (n:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hh : ‖(n:ℂ)-1‖ = (n:ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  have h := norm_add_le (-((n:ℂ)-1) * balance s 0 + balance s 1) ((-2) * balance s 2)
  have hu := h.trans (add_le_add_left (norm_add_le _ _) _)
  rw [← telescope n s hs,norm_mul,norm_mul,norm_mul,norm_neg,hh,norm_neg] at hu
  norm_num at hu
  by_contra! he
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  norm_num [jumps] at h₀ h₁ h₂
  linarith only [hu,h₀,h₁,h₂]

theorem line_ne (i : Fin 3) (j : Fin 4) : Arch.q i ≠ Arch.pole j := by
  intro h
  have hh := Arch.line_pole_gap i j
  rw [h,sub_self,abs_zero] at hh
  exact (Arch.line_r_pos i).not_ge hh

theorem line_sum (i : Fin 3) {m : Fin 4 → ℕ} {R : Fin 4 → ℂ[X]}
    (hd : ∀ j, (R j).natDegree < m j) :
    Mass (fun y => ∑ j, (R j).eval (linePoint (Arch.q i) y) /
        (linePoint (Arch.q i) y - (Arch.pole j:ℂ))^(m j))
      (balance (fun j => (R j).coeff (m j-1)) i) := by
  unfold balance
  apply Mass.sum
  exact fun j _ => pole (line_ne i j) (hd j)

theorem weight_eq {q r c : ℝ} (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (y : ℝ) (v : ℂ)
    (hr : 0 < r) (hc : 0 ≤ c) :
    ‖lineSample q r c t m y * v‖ =
    6*c*(‖v / (∏ a, (linePoint q y - (t a:ℂ))^(m a))‖ / lineDensity r y) := by
  rw [lineSample,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_pos (lineDensity_pos hr _),norm_div]
  norm_num
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Erdos699.Peaks.Eight.FourPoint.Vertical
