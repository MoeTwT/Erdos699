module

public import Erdos699.EightFourRealSeparated
public import Erdos699.EightFourRealToeplitz
import Mathlib.Tactic.NormNum

/-!
# An integrable majorant for the four-pole Hankel kernel

After grouping by line, every nonconstant factor has the form
2R/(R²+y²). Its integral against dy/(2π) is one. The remaining
constant is explicit in the three group sizes and the pole data.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset
variable {k : ℕ}

set_option maxHeartbeats 600000

def lineDensity (R y : ℝ) : ℝ := ((R/2) * lineWeight R y)⁻¹

private theorem group_densities (a : Fin k → Fin 3) (r : Fin 3 → ℝ) (y : Fin k → ℝ) :
    (∏ c, ∏ i, lineDensity (r c) (groupHeights a y c i)) =
      ∏ i, lineDensity (r (a i)) (y i) := by
  rw [← prod_fiberwise univ a (fun i => lineDensity (r (a i)) (y i))]
  refine prod_congr rfl (fun c _ => ?_)
  calc
    _ = ∏ i ∈ lineGroup a c, lineDensity (r c) (y i) :=
      (group_prod (lineGroup a c) (fun i => lineDensity (r c) (y i))).symm
    _ = _ := prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])

def groupCost (q r ρ : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (k l L : ℕ) : ℝ :=
  linePrice q ρ t m k l * lineSampleConstant r l (L-l)

/-- Pointwise bound with one normalized Cauchy density per real variable. -/
theorem line_majorant (e : Fin k ↪ Fin (k+2)) (a : Fin k → Fin 3) (q r ρ : Fin 3 → ℝ)
    (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ c d, c ≠ d → (q d - q c)^2 = ρ c * ρ d)
    (hp : ∀ c, 0 ≤ ρ c) (hq : ∀ c, 0 ≤ q c) (hr : ∀ c, 0 < r c)
    (hb : ∀ c, (1+q c)^2 + (r c)^2 ≤ 121)
    (hg : ∀ c d, c ≠ d → (r c)^2 + (r d)^2 ≤ (q c - q d)^2)
    (hd : ∀ c u, r c ≤ |q c - t u|)
    (hL : ∀ c, 2 * ((L c + k : ℕ) : ℝ) ≤ ∑ u, (m u : ℝ) * (r c/(q c-t u))^2)
    (hl : ∀ c, (lineGroup a c).card ≤ L c) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det /
        (∏ i, ∏ u, (x i - (t u : ℂ)) ^ m u)‖ ≤
      (2 * 121 ^ k * ∏ c, groupCost (q c) (r c) (ρ c) t m k (lineGroup a c).card (L c)) *
        ∏ i, lineDensity (r (a i)) (y i) := by
  refine (separated_kernel (e:=e) a q r ρ y t m L hinj hρ hq hr hb hg hd hL).trans ?_
  have hprice (c : Fin 3) : 0 ≤ linePrice (q c) (ρ c) t m k (lineGroup a c).card :=
    div_nonneg (pow_nonneg (hp c) _) (pow_nonneg (Real.exp_pos _).le _)
  rw [mul_assoc (2 * 121 ^ k), ← group_densities a r y, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (pow_nonneg (by norm_num) _))
  refine prod_le_prod₀ (fun c _ => mul_nonneg (hprice c) (div_nonneg (sq_nonneg _)
    (prod_nonneg (fun _ _ => pow_nonneg (lineWeight_pos _ _).le _)))) (fun c _ => ?_)
  rw [groupCost, mul_assoc]
  have h := line_sample_decay (hr c) (groupHeights a y c) (L c - (lineGroup a c).card)
  rw [Nat.add_sub_of_le (hl c)] at h
  exact mul_le_mul_of_nonneg_left h (hprice c)

end Erdos699.Peaks.Eight.FourPoint
