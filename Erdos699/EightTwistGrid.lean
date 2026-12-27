module

public import Erdos699.EightTwistDen
import all Erdos699.EightTwistDen

/-!
# Large common divisors at a grid point

A large common divisor of n-t and j-s gives a rational point close to
j/n. At a prime power, the no-carry condition supplies a suitable s.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

private theorem slot_cost {n a b j : ℕ} (hn : 2^100000000 ≤ n) (hn' : 0 < n)
    (hb : b^1000000 ≤ n^230200) (hd : Nat.dist (b*j) (a*n) ≤ 7*b) :
    (b^2 * max b (Nat.dist (b*j) (a*n)))^1000000 ≤ n^690630 ∧
    Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980 := by
  have hm : b^2 * max b (Nat.dist (b*j) (a*n)) ≤ 7*b^3 := by
    refine (Nat.mul_le_mul_left (b^2) (max_le (Nat.le_mul_of_pos_left _
      (by decide : 0 < 7)) hd)).trans_eq ?_
    ring
  have h1 := Twist.cost (k:=3) hn (by decide +kernel : 7 ≤ 2^400) hb
  have h2 := Twist.cost (k:=1) hn (by decide +kernel : 7 ≤ 2^400) hb
  rw [pow_one] at h2
  exact ⟨(Nat.pow_le_pow_left hm _).trans (h1.trans (Nat.pow_le_pow_right hn' (by decide))),
    (Nat.pow_le_pow_left hd _).trans (h2.trans (Nat.pow_le_pow_right hn' (by decide)))⟩

theorem slot_divisor_lt {n j t s d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : s ≤ t) (hdt : d ∣ n-t) (hds : d ∣ j-s) :
    d^1000000 < n^769800 := by
  by_contra! h
  obtain ⟨b,hb⟩ := hdt
  obtain ⟨a,ha⟩ := hds
  have hpos : 0 < d*b := by rw [← hb]; omega
  have hd0 := Nat.pos_of_mul_pos_right hpos
  have hb0 := Nat.pos_of_mul_pos_left hpos
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ hd0
    rw [← ha,← hb]
    omega
  have hi : b^1000000 ≤ n^230200 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < n) 769800)
    rw [← pow_add]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← mul_pow,← hb]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have he : b*(j-s) = a*(n-t) := by rw [ha,hb]; ring
  have hv : Nat.dist (b*j) (a*n) ≤ 7*b := by
    have h1 := Nat.mul_le_mul_left b (show s ≤ j by omega)
    have h2 := Nat.mul_le_mul_left a (show t ≤ n by omega)
    have h3 := Nat.mul_le_mul (show s ≤ 7 by omega) (le_refl b)
    have h4 := Nat.mul_le_mul (show t ≤ 7 by omega) hab
    rw [Nat.mul_comm s b] at h3
    rw [Nat.mul_comm t a] at h4
    rw [Nat.mul_sub,Nat.mul_sub] at he
    rw [Nat.dist_eq_max_sub_min]
    omega
  obtain ⟨h1,h2⟩ := slot_cost (large hij hj hbad) (by omega) hi hv
  exact hbad (rational_strip_twist hij hj hb0 hab h1 h2)

theorem slot_gcd_lt {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : s ≤ t) :
    (Nat.gcd (n-t) (j-s))^1000000 < n^769800 :=
  slot_divisor_lt hij hj hbad ht hs (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem slot_carry_of_large {n j t q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hd : q ∣ n-t) (hl : n^769800 ≤ q^1000000) :
    t < j % q := by
  by_contra! hs
  exact hl.not_gt (slot_divisor_lt hij hj hbad ht hs hd (Nat.dvd_sub_mod j))

theorem slot_power_lt {n j t p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hp : p.Prime) (hpi : 8 ≤ p) (hd : p^e ∣ n-t) :
    (p^e)^1000000 < n^769800 := by
  by_cases he : e = 0
  · exact slot_divisor_lt hij hj hbad ht (Nat.zero_le t) hd (by rw [he,pow_zero]; exact one_dvd _)
  have hep := Nat.pos_of_ne_zero he
  have h9 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  have hq : 8 < p^e := h9.trans_le (Nat.le_self_pow he p)
  have hr : n % p^e = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (by omega : t < p^e))
  have hp1 : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) hep
    (by rw [hr,Nat.mod_eq_of_lt hq]; exact ht)
  have hs : j % p^e ≤ t := by
    by_contra! h
    have hp2 := E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) hep (by omega)
    exact hbad ⟨p,hp,hpi,Nat.dvd_gcd hp1 hp2⟩
  exact slot_divisor_lt hij hj hbad ht hs hd (Nat.dvd_sub_mod j)

theorem of_large_slot_power {n j t p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (ht : t < 8) (hp : p.Prime) (hpi : 8 ≤ p) (hd : p^e ∣ n-t)
    (hl : n^769800 ≤ (p^e)^1000000) :
    ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  exact hl.not_gt (slot_power_lt hij hj hbad ht hp hpi hd)

end Erdos699.Peaks.Eight
