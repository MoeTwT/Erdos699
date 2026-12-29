module

public import Erdos699.EightJointForm
public import Erdos699.EightJointRaysData
import all Erdos699.EightLineCoverLoss
import all Erdos699.EightKrawtchoukSize

/-!
# Denominators of ratios between exceptional columns

A pair of exceptional columns on a rational ray carries a factor for
each primitive direction of its two digits. Every prime power in the
large-prime mass divides the first column or one of those factors.
The estimate uses all prime powers, with no upper cutoff on the row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j k a b : ℕ}

private theorem digit_bound {x z : ℕ} (hx : 0 < x) (h : z ≤ x^3) (hn : x^100000000 ≤ n) :
    z^3000 ≤ n := by
  refine (Nat.pow_le_pow_left h 3000).trans (le_trans ?_ hn)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

private theorem avoid_direction (h : Fails n j) (h' : Fails n k) (hlt : j < k)
    (z : Rays.DigitPair) (hz : z ∈ Rays.directions) : z.1.val*k ≠ z.2.val*j := by
  intro he
  have hu := (mem_filter.mp hz).2.1
  have huv : z.1.val ≤ z.2.val :=
    le_of_mul_le_mul_right (he.le.trans (Nat.mul_le_mul_left _ hlt.le))
      (Nat.zero_lt_of_lt hlt)
  have ht := ratio h h' hlt.ne (a := (z.1.val : ℤ)) (b := (z.2.val : ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast he)
  rw [Int.natAbs_natCast] at ht
  exact ht.not_ge (digit_bound (by decide : 0 < 2) (by omega) (large h.1 h.2.1 h.2.2))

theorem ray_divides (h : Fails n j) (h' : Fails n k) (he : a*k = b*j) :
    (∏ p ∈ primes n, top n 8 p) ∣ j * (420 * Rays.product a b) := by
  apply all_dvd
  intro p hp
  obtain ⟨ht,_,_,_,_⟩ := point h.1 h.2.1 h.2.2 hp
  obtain ⟨hr,hx⟩ := (both h).1.2 p hp
  obtain ⟨hs,hy⟩ := (both h').1.2 p hp
  by_cases hz : j%p = 0
  · rw [hz, Nat.sub_zero] at hx
    exact dvd_mul_of_dvd_left hx _
  apply dvd_mul_of_dvd_right
  apply Rays.product_dvd (r := j%p) (s := k%p) (by omega) (by omega) (by omega)
  have hv := dvd_sub (dvd_mul_of_dvd_right (cast_dvd hx) (b:ℤ))
    (dvd_mul_of_dvd_right (cast_dvd hy) (a:ℤ))
  have he' : (a:ℤ)*k = (b:ℤ)*j := by exact_mod_cast he
  convert hv using 1
  rw [mul_sub, mul_sub, he']
  ring

private theorem ray_arithmetic {C U : ℕ} (hn : 1 < n)
    (hc : C^1000000 ≤ n^2) (hu : U^1000000 ≤ n^2928088)
    (hl : n^8 ≤ C*U*n*b^36) : n^4071909 < b^36000000 := by
  by_contra! h
  have hf := Nat.pow_le_pow_left hl 1000000
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul b] at hf
  have he := hf.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu)) h)
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add] at he
  exact (Nat.pow_lt_pow_right hn (by decide :
    2+2928088+1000000+4071909 < 8*1000000)).not_ge he

private theorem ray_constant {x : ℕ} (hx : 0 < x) (hn : x^100000000 ≤ n) :
    (x^150)^1000000 ≤ n^2 := by
  refine le_trans ?_ (Nat.pow_le_pow_left hn 2)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

/-- A uniform exponent of more than 0.1131 for the larger entry of the ray. -/
theorem ratio_mass (h : Fails n j) (h' : Fails n k) (hlt : j < k)
    (ha : 0 < a) (hab : a ≤ b) (he : a*k = b*j) :
    n^4071909 < b^36000000 := by
  have hj := h.2.1
  have hij := h.1
  have hn : 14 ≤ n := by omega
  have hn' : 1 < n := by omega
  have hd := ray_divides h h' he
  have hp := Rays.product_pos ha he (avoid_direction h h' hlt)
  have hu := (Nat.le_of_dvd (Nat.mul_pos (Nat.zero_lt_of_lt hij)
      (Nat.mul_pos (by decide) hp)) hd).trans
    (Nat.mul_le_mul (show j ≤ n by omega) (Nat.mul_le_mul_left _ (Rays.product_le hab)))
  have hl : n^8 ≤ 2^24 * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^8 * (8:ℕ).factorial) * n.choose 8 := by
      rw [mul_pow, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 8)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have ht : 0 < ∏ p ∈ primes n, top n 8 p :=
    prod_pos fun _ hq => pow_pos (PairMass.mem hq).1.pos _
  have hv := LineCover.choose_mass (lt_of_lt_of_le (by decide : 8 < 14) hn)
  have hx := large hij hj h.2.2
  have hm := Krawtchouk.peak_total hx hn
  change (mass n 8)^1000000 ≤ n^2928088 at hm
  refine ray_arithmetic hn' (ray_constant (by decide : 0 < 2) hx) hm (hl.trans ?_)
  refine (Nat.mul_le_mul_left _ ((Nat.le_of_dvd (Nat.mul_pos (mass_pos n 8) ht) hv).trans
    (Nat.mul_le_mul_left _ hu))).trans ?_
  rw [mul_pow]
  calc
    _ = (2^24*420*7^36)*mass n 8*n*b^36 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))

theorem ratio_ninth (h : Fails n j) (h' : Fails n k) (hlt : j < k)
    (ha : 0 < a) (hab : a ≤ b) (he : a*k = b*j) : n < b^9 := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.zero_lt_of_lt h.1)
    (h.2.1.trans (Nat.div_le_self _ _))
  by_contra! hv
  apply (ratio_mass h h' hlt ha hab he).not_ge
  rw [show 36000000 = 9*4000000 by decide, pow_mul]
  exact (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right hn (by decide))

theorem ratio_tenth (h : Fails n j) (h' : Fails n k) (hlt : j < k)
    (ha : 0 < a) (hab : a ≤ b) (he : a*k = b*j) : n < b^10 :=
  (ratio_ninth h h' hlt ha hab he).trans_le (Nat.pow_le_pow_right (ha.trans_le hab) (by decide))

end Erdos699.Peaks.Eight.JointForm
