module

public import Erdos699.EightNext25Scale
public import Erdos699.EightFreshReserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Scaling the selected samples by 512

The integer poles stay fixed in every arithmetic statement. Here the complex
sample points and their radii change scale after the selection argument.
Reflecting the column labels bounds the sum of the two alternant degrees.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Matrix Finset Polynomial FourPoint

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {k : ℕ}

theorem alt_scale (d : Fin k → ℕ) (z : Fin k → ℂ) :
    (Matrix.of fun i j => (512*z i) ^ d j).det =
      512 ^ (∑ j, d j) * (Matrix.of fun i j => (z i)^d j).det := by
  have he : (Matrix.of fun i j => (512*z i)^d j) =
      Matrix.of fun i j => (512:ℂ)^d j * (Matrix.of fun i j => (z i)^d j) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, mul_pow]
  rw [he, det_mul_row, prod_pow_eq_pow_sum]

theorem point_scale (q y : ℝ) : linePoint (512*q) (512*y) = 512*linePoint q y := by
  simp only [linePoint, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem density_scale (r y : ℝ) : lineDensity (512*r) (512*y) = lineDensity r y / 512 := by
  rw [lineDensity, lineDensity, lineWeight, lineWeight,
      mul_div_mul_left _ _ (by norm_num : (512:ℝ) ≠ 0)]
  rw [show 512*r/2 * (1 + (y/r)^2) = 512*(r/2 * (1 + (y/r)^2)) by ring,
      _root_.mul_inv_rev, div_eq_mul_inv _ (512:ℝ)]

theorem sample_scale (q r c : ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (y : ℝ) :
    (512:ℂ) ^ (∑ i, m i) * lineSample (512*q) (512*r) c (fun j => 512*t j) m (512*y) =
      512 * lineSample q r c t m y := by
  have he (i : Fin 4) : linePoint (512*q) (512*y) - ((512*t i:ℝ):ℂ) =
      512 * (linePoint q y - (t i:ℂ)) := by
    rw [point_scale, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_sub]
  simp only [lineSample, he, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, density_scale,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  let U := ∏ i, (linePoint q y - (t i:ℂ)) ^ m i
  let V := (512:ℂ) ^ (∑ i, m i)
  let B := (lineDensity r y:ℂ)
  change V * (6 * (c:ℂ) / (B / 512 * (V * U))) = 512 * (6 * (c:ℂ) / (B * U))
  have hv : V ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show B / 512 * (V * U) = V * (B * U / 512) by ring,
      ← mul_div_assoc, mul_div_mul_left _ _ hv, div_div_eq_mul_div]
  ring

theorem selected_scale (e : Fin k ↪ Fin (k+2)) (z w v : Fin k → ℂ) (S : ℕ)
    (hw : ∀ i, 512^S * v i = 512 * w i) :
    (512:ℝ)^(k*S) * ‖(∏ i, v i) * ((vandermonde (fun i => 512*z i)).det *
        (Matrix.of fun i j => (512*z i) ^ (e j).val).det)‖ ≤
      512^(k*(k+2)) * ‖(∏ i, w i) * ((vandermonde z).det *
        (Matrix.of fun i j => z i ^ (e j).val).det)‖ := by
  have hprod : (512:ℂ)^(k*S) * (∏ i, v i) = 512^k * (∏ i, w i) := by
    have h : (∏ i, 512^S * v i) = (∏ i, 512 * w i) := prod_congr rfl (fun i _ => hw i)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm S k] using h
  have hv : (vandermonde (fun i => 512*z i)).det =
      512 ^ (∑ i : Fin k, i.val) * (vandermonde z).det := by
    exact alt_scale Fin.val z
  let N := k + ((∑ i : Fin k, i.val) + (∑ i, (e i).val))
  have hn : N ≤ k*(k+2) := (Nat.add_le_add_left (Next25.exponents_le e) k).trans_eq (by ring)
  have he : (512:ℂ)^(k*S) * ((∏ i, v i) * ((vandermonde (fun i => 512*z i)).det *
        (Matrix.of fun i j => (512*z i) ^ (e j).val).det)) =
      512^N * ((∏ i, w i) * ((vandermonde z).det *
        (Matrix.of fun i j => z i ^ (e j).val).det)) := by
    rw [← mul_assoc, hprod, hv, alt_scale (fun j => (e j).val) z]
    unfold N
    rw [pow_add, pow_add]
    ring
  have h := congrArg norm he
  rw [norm_mul, norm_pow, norm_mul ((512:ℂ)^N), norm_pow,
    show ‖(512:ℂ)‖ = 512 by norm_num] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _))

theorem scaled_three_line_minor {k : ℕ} (D P : ℂ[X]) (e : Fin k ↪ Fin (k+2))
    (q r s ρ c : Fin 3 → ℝ) (t : Fin 4 → ℝ) (m : Fin 4 → ℕ) (L : Fin 3 → ℕ)
    (hinj : Function.Injective q) (hρ : ∀ i j, i ≠ j → (q j - q i)^2 = ρ i * ρ j)
    (hp : ∀ i, 0 ≤ ρ i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hb : ∀ i, (1+q i)^2 + (s i)^2 ≤ 121)
    (hg : ∀ i j, i ≠ j → (s i)^2 + (s j)^2 ≤ (q i - q j)^2)
    (hd : ∀ i u, r i ≤ |q i - t u|)
    (hL : ∀ i, Reserve.Available (q i) (r i) (s i) t m (L i) k)
    (hl : ∀ i, k ≤ L i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ Q : ℂ[X], Q.natDegree ≤ 2*k → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (512*q i) (512*r i) (c i) (fun j => 512*t j) m y *
          Q.eval (linePoint (512*q i) y)‖) :
    ∃ l : Fin 3 → ℕ, (∑ i, l i) = k ∧
      (512:ℝ)^(k * ∑ j, m j) * ((k.factorial : ℝ) * ‖((hankel D P k).submatrix id e).det‖) ≤
        512^(k*(k+2)) * (2 * 121 ^ k * ∏ i, (6 * c i) ^ l i *
          groupCost (q i) (r i) (ρ i) t m k (l i) (L i)) := by
  let x (j : Fin 3 × ℝ) := linePoint (q j.1) j.2
  let w (j : Fin 3 × ℝ) := lineSample (q j.1) (r j.1) (c j.1) t m j.2
  let v (j : Fin 3 × ℝ) := lineSample (512*q j.1) (512*r j.1) (c j.1)
    (fun i => 512*t i) m (512*j.2)
  obtain ⟨f,hf⟩ := Select.hankel_bound D P e (fun j => 512*x j) v (fun Q hQ => by
    obtain ⟨i,y,he⟩ := h Q hQ
    refine ⟨(i,y/512),?_⟩
    dsimp only [x,v]
    rw [← point_scale,mul_div_cancel₀ _ (by norm_num : (512:ℝ) ≠ 0)]
    exact he)
  let a := fun i => (f i).1
  let y := fun i => (f i).2
  rw [norm_mul,Complex.norm_natCast] at hf
  have hscale := selected_scale e (fun i => x (f i)) (fun i => w (f i))
    (fun i => v (f i)) (∑ j, m j) (fun i => sample_scale _ _ _ _ _ _)
  have hbound := Reserve.weighted_line_majorant e a q r s ρ c y t m L hinj hρ hp hq hr hs
    hb hg hd hL hl hc
  refine ⟨fun i => (lineGroup a i).card,lineGroup_total a,?_⟩
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans (hscale.trans
    (mul_le_mul_of_nonneg_left hbound (by positivity)))

end Erdos699.Peaks.Eight.Hk.Neighbors
