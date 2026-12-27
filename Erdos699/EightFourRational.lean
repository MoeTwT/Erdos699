module

public import Erdos699.EightFourWitness
public import Erdos699.EightFourMinor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Good-prime powers divide the unscaled numerator

Pass from the integral witness to the usual rational Hankel matrix.
The auxiliary power of 504 cancels for every prime greater than nine.
The selected columns work simultaneously for every such prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
set_option maxHeartbeats 1800000

private theorem scaled_moments {m : Fin 4 → ℕ} {n : ℕ} {N : ℤ[X]} {P : ℚ[X]}
    (hn : ∀ i, (X - C (nodes i))^(m i) ∣ N - C (scale m * data n i))
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) (k : ℕ) :
    (integralHankel nodes m N k).map (Int.castRingHom ℚ) =
      (scale m : ℚ) • hankel (denominator poles m) P k := by
  let φ := Int.castRingHom ℚ
  let z : ℚ := scale m
  let D := denominator poles m
  have ht : φ ∘ nodes = poles := by
    funext i
    fin_cases i <;> norm_num [φ, nodes, locations, poles]
  have hc : φ ∘ (fun i => scale m * data n i) = fun i => z * values n i := by
    funext i
    fin_cases i <;> simp [φ, z, data, values]
  have hv : D ∣ N.map φ - C z * P := by
    have hi := contact_map (c:=fun i => scale m * data n i) φ hn
    rw [ht, hc] at hi
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ h => (pairwise_coprime_X_sub_C poles_injective h).pow) (fun i _ => ?_)
    have h := hi i
    rw [map_mul] at h
    rw [show N.map φ - C z * P = N.map φ - C z * C (values n i) -
      C z * (P - C (values n i)) by ring]
    exact dvd_sub h ((hp i).mul_left _)
  rw [integral_map, ht]
  ext i j
  change moment D (N.map φ) (i.val+j.val) = z * moment D P (i.val+j.val)
  have he : D ∣ X^(i.val+j.val) * N.map φ - X^(i.val+j.val) * (C z * P) := by
    rw [← mul_sub]
    exact hv.mul_left _
  rw [moment, moment, modByMonic_eq_of_dvd_sub (monic_denominator poles m) he,
    mul_left_comm _ (C z), ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

private theorem away {p : ℕ} (h : p.Prime) (hp : 9 < p) :
    IsCoprime (p:ℤ) 504 := by
  have hq : Nat.Coprime p 504 := by
    rw [show (504:ℕ) = 7 * 8 * 9 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.coprime_of_lt_prime (by decide) (by omega) h),
      (Nat.coprime_of_lt_prime (by decide) (by omega) h)⟩,
      (Nat.coprime_of_lt_prime (by decide) hp h)⟩
  exact hq.isCoprime

private theorem cancel_scale {m : Fin 4 → ℕ} {k p b : ℕ} {q : ℚ} {a : ℤ}
    (h : p.Prime) (hp : 9 < p) (he : (a:ℚ) = (scale m:ℚ)^k * q)
    (hd : (p:ℤ)^b ∣ a) : (p:ℤ)^b ∣ q.num := by
  have he' : a * (q.den:ℤ) = scale m ^ k * q.num := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [he, mul_assoc, Rat.mul_den_eq_num]
  have hc : IsCoprime ((p:ℤ)^b) (scale m ^ k) := by
    unfold scale
    exact (away h hp).pow.pow_right.pow_right
  exact hc.dvd_of_dvd_mul_left (he' ▸ hd.mul_right (q.den:ℤ))

theorem numerator {n k : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]} (hn : 2 ≤ n)
    (hm : ∀ i, k < m i) (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ ∀ p : ℕ, p.Prime → 9 < p → ∀ b J, enough m p k b J → (p:ℤ)^b ∣ q.num := by
  obtain ⟨N,e,hN,he,hd⟩ := simultaneous hn hm
  let a := ((integralHankel nodes m N k).submatrix id e).det
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  have hscale : (a:ℚ) = (scale m:ℚ)^k * q := by
    change Int.castRingHom ℚ ((integralHankel nodes m N k).submatrix id e).det = _
    rw [RingHom.map_det_submatrix, scaled_moments hN hp]
    change ((scale m:ℚ) • (hankel (denominator poles m) P k).submatrix id e).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  refine ⟨e,?_,fun p h h9 b J hJ => cancel_scale h h9 hscale (hd p h h9 b J hJ)⟩
  intro hz
  change q = 0 at hz
  rw [hz, mul_zero] at hscale
  exact he (by exact_mod_cast hscale : a = 0)

end Erdos699.Peaks.Eight.FourPoint
