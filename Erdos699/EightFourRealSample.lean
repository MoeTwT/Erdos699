module

public import Erdos699.EightFourRealMajorant
import Mathlib.Tactic.NormNum

/-!
# Weighted point evaluations on three lines

The Cauchy densities in the sample weights cancel the pointwise majorant.
The horizontal factors only depend on how many points lie on each line.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Finset
variable {k : ℕ}

set_option maxHeartbeats 550000

def lineSample (q r c : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (y : ℝ) : ℂ :=
  (6 * (c : ℂ)) / ((lineDensity r y : ℂ) * ∏ a, (linePoint q y - (t a : ℂ)) ^ m a)

theorem lineDensity_pos {R : ℝ} (hR : 0 < R) (y : ℝ) : 0 < lineDensity R y :=
  inv_pos.mpr (mul_pos (half_pos hR) (lineWeight_pos R y))

theorem lineGroup_total (a : Fin k → Fin 3) : (∑ i, (lineGroup a i).card) = k := by
  simpa [lineGroup] using (sum_fiberwise univ a (fun _ => (1 : ℕ)))

private theorem sample_factor (N B : Fin k → ℝ) (D : Fin k → ℂ) (Z : ℂ)
    (hn : ∀ i, 0 ≤ N i) (hb : ∀ i, 0 < B i) :
    ‖(∏ i, (6 * (N i : ℂ)) / ((B i : ℂ) * D i)) * Z‖ =
      ((∏ i, 6 * N i) / ∏ i, B i) * ‖Z / ∏ i, D i‖ := by
  have he : (∏ i, (6 * (N i : ℂ)) / ((B i : ℂ) * D i)) * Z =
      ((∏ i, 6 * (N i : ℂ)) / ∏ i, (B i : ℂ)) * (Z / ∏ i, D i) := by
    rw [prod_div_distrib]
    simp only [prod_mul_distrib, div_eq_mul_inv, _root_.mul_inv_rev]
    ac_rfl
  have hN (i) : ‖6 * (N i : ℂ)‖ = 6 * N i := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (hn i))
  rw [he, norm_mul, norm_div, norm_prod, norm_prod]
  simp only [hN, Complex.norm_of_nonneg (hb _).le]

theorem weighted_line_majorant (e : Fin k ↪ Fin (k+2)) (a : Fin k → Fin 3)
    (q r ρ c : Fin 3 → ℝ) (y : Fin k → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, (1+q i)^2 + (r i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (r i)^2 + (r j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, 2 * ((L i + k : ℕ) : ℝ) ≤ ∑ u, (m u : ℝ) * (r i/(q i-t u))^2)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i) :
    let x := fun i => linePoint (q (a i)) (y i)
    ‖(∏ i, lineSample (q (a i)) (r (a i)) (c (a i)) t m (y i)) *
        ((vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det)‖ ≤
      2 * 121 ^ k * ∏ i, (6 * c i) ^ (lineGroup a i).card *
        groupCost (q i) (r i) (ρ i) t m k (lineGroup a i).card (L i) := by
  intro x
  let B := fun i => lineDensity (r (a i)) (y i)
  let N := ∏ i, 6 * c (a i)
  have hB (i) : 0 < B i := lineDensity_pos (hr _) _
  have hBp : 0 < ∏ i, B i := prod_pos (fun i _ => hB i)
  have hN : 0 ≤ N := prod_nonneg (fun _ _ => mul_nonneg (by norm_num) (hc _))
  have hcard (i : Fin 3) : (lineGroup a i).card ≤ L i :=
    (card_le_univ _).trans ((Fintype.card_fin k).le.trans (hl i))
  have hg₀ := line_majorant e a q r ρ y t m L hinj hρ hp hq hr hb hg hd hL hcard
  have hn : N = ∏ i, (6 * c i) ^ (lineGroup a i).card := by
    simpa only [lineGroup, prod_const] using
      (prod_fiberwise' univ a (fun i => 6 * c i)).symm
  refine (sample_factor (fun i => c (a i)) B
    (fun i => ∏ u, (x i - (t u : ℂ)) ^ m u)
    ((vandermonde x).det * (Matrix.of fun i j => x i ^ (e j).val).det)
    (fun i => hc _) hB).trans_le ?_
  refine (mul_le_mul_of_nonneg_left hg₀ (div_nonneg hN hBp.le)).trans_eq ?_
  have he (z : ℝ) : N / (∏ i, B i) * (z * ∏ i, B i) = N * z := by
    rw [mul_comm z, ← mul_assoc, div_mul_cancel₀ _ hBp.ne']
  rw [he, hn, prod_mul_distrib]
  ac_rfl

end Erdos699.Peaks.Eight.FourPoint
