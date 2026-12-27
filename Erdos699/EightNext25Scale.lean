module

public import Erdos699.EightFourLocalDet
public import Erdos699.EightFreshReserve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Scaling the selected samples by sixteen

The integer poles stay fixed in every arithmetic statement. Here the complex
sample points and their radii change scale after the selection argument.
Reflecting the column labels bounds the sum of the two alternant degrees.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Matrix Finset Polynomial FourPoint

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {k : ℕ}

theorem exponents_le (e : Fin k ↪ Fin (k+2)) :
    (∑ i : Fin k, i.val) + (∑ i, (e i).val) ≤ k*(k+1) := by
  let a (i : Fin k) := k+1-(e i).val
  have ha : Function.Injective a := by
    intro i j h
    apply e.injective
    apply Fin.ext
    unfold a at h
    have := (e i).isLt
    have := (e j).isLt
    omega
  have h := Local.initial_le (w:=fun n => (n:ℤ)) (fun i j hij => Int.ofNat_le.mpr hij) ha
  rw [← Fin.sum_univ_eq_sum_range] at h
  have hi (i : Fin k) : (a i:ℤ) = ((k+1:ℕ):ℤ) - (e i).val :=
    Int.ofNat_sub (by have := (e i).isLt; omega)
  simp only [hi, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact_mod_cast (le_sub_iff_add_le.mp h)

theorem alt_scale (d : Fin k → ℕ) (z : Fin k → ℂ) :
    (Matrix.of fun i j => (16*z i) ^ d j).det =
      16 ^ (∑ j, d j) * (Matrix.of fun i j => (z i)^d j).det := by
  have he : (Matrix.of fun i j => (16*z i)^d j) =
      Matrix.of fun i j => (16:ℂ)^d j * (Matrix.of fun i j => (z i)^d j) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, mul_pow]
  rw [he, det_mul_row, prod_pow_eq_pow_sum]

theorem point_scale (q y : ℝ) : linePoint (16*q) (16*y) = 16*linePoint q y := by
  simp only [linePoint, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem density_scale (r y : ℝ) : lineDensity (16*r) (16*y) = lineDensity r y / 16 := by
  rw [lineDensity, lineDensity, lineWeight, lineWeight,
      mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)]
  rw [show 16*r/2 * (1 + (y/r)^2) = 16*(r/2 * (1 + (y/r)^2)) by ring,
      _root_.mul_inv_rev, div_eq_mul_inv _ (16:ℝ)]

theorem sample_scale (q r c : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (y : ℝ) :
    (16:ℂ) ^ (∑ i, m i) * lineSample (16*q) (16*r) c (fun j => 16*t j) m (16*y) =
      16 * lineSample q r c t m y := by
  have he (i : Fin 4) : linePoint (16*q) (16*y) - ((16*t i:ℝ):ℂ) =
      16 * (linePoint q y - (t i:ℂ)) := by
    rw [point_scale, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_sub]
  simp only [lineSample, he, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, density_scale,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  let U := ∏ i, (linePoint q y - (t i:ℂ)) ^ m i
  let V := (16:ℂ) ^ (∑ i, m i)
  let B := (lineDensity r y:ℂ)
  change V * (6 * (c:ℂ) / (B / 16 * (V * U))) = 16 * (6 * (c:ℂ) / (B * U))
  have hv : V ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show B / 16 * (V * U) = V * (B * U / 16) by ring,
      ← mul_div_assoc, mul_div_mul_left _ _ hv, div_div_eq_mul_div]
  ring

theorem selected_scale (e : Fin k ↪ Fin (k+2)) (z w v : Fin k → ℂ) (S : ℕ)
    (hw : ∀ i, 16^S * v i = 16 * w i) :
    (16:ℝ)^(k*S) * ‖(∏ i, v i) * ((vandermonde (fun i => 16*z i)).det *
        (Matrix.of fun i j => (16*z i) ^ (e j).val).det)‖ ≤
      16^(k*(k+2)) * ‖(∏ i, w i) * ((vandermonde z).det *
        (Matrix.of fun i j => z i ^ (e j).val).det)‖ := by
  have hprod : (16:ℂ)^(k*S) * (∏ i, v i) = 16^k * (∏ i, w i) := by
    have h : (∏ i, 16^S * v i) = (∏ i, 16 * w i) := prod_congr rfl (fun i _ => hw i)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm S k] using h
  have hv : (vandermonde (fun i => 16*z i)).det =
      16 ^ (∑ i : Fin k, i.val) * (vandermonde z).det := by
    exact alt_scale Fin.val z
  let N := k + ((∑ i : Fin k, i.val) + (∑ i, (e i).val))
  have hn : N ≤ k*(k+2) := (Nat.add_le_add_left (exponents_le e) k).trans_eq (by ring)
  have he : (16:ℂ)^(k*S) * ((∏ i, v i) * ((vandermonde (fun i => 16*z i)).det *
        (Matrix.of fun i j => (16*z i) ^ (e j).val).det)) =
      16^N * ((∏ i, w i) * ((vandermonde z).det *
        (Matrix.of fun i j => z i ^ (e j).val).det)) := by
    rw [← mul_assoc, hprod, hv, alt_scale (fun j => (e j).val) z]
    unfold N
    rw [pow_add, pow_add]
    ring
  have h := congrArg norm he
  rw [norm_mul, norm_pow, norm_mul ((16:ℂ)^N), norm_pow,
    show ‖(16:ℂ)‖ = 16 by norm_num] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _))

end Erdos699.Peaks.Eight.Hk.Next25
