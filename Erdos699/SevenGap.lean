module

public import Erdos699.SevenFactors
public import Erdos699.SevenInitial

/-!
# Spacing at a fixed triple of positions

Consider two rows n < m with identical offsets. Take the smaller
power of each prime across the two rows. Their product divides d = m−n.
If all three come from n, this product exceeds n². Two powers from m
already exceed m. In the mixed case with just one power from m,
the lower bounds yield d^26400 > n^28799 m^26400057, so d > n².
-/

@[expose] public section
namespace Erdos699.Seven
open Finset Peaks Peaks.Slots

set_option exponentiation.threshold 1000000

/-- The row admits at least one failure at index seven. -/
def Bad (n : ℕ) : Prop :=
  ∃ j : ℕ, 7 < j ∧ j ≤ n/2 ∧
    ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)

theorem floor_of_bad {n : ℕ} (h : Bad n) : 2^524288 ≤ n := by
  obtain ⟨_,hij,hj,hb⟩ := h
  exact le_of_not_gt (fun hu => hb (seven_initial hij hj hu))

private theorem two_large {n a b c : ℕ} (hc : c ≤ n)
    (h : n^55199 < (a*b*c)^26400) : n^28799 < (a*b)^26400 := by
  by_contra! hle
  rw [mul_pow] at h
  exact (not_le_of_gt h) ((Nat.mul_le_mul hle (Nat.pow_le_pow_left hc _)).trans_eq
    (pow_add n 28799 26400).symm)

private structure Bounds (n a b c : ℕ) : Prop where
  singleA : n^12057 < a^26400
  singleB : n^12057 < b^26400
  singleC : n^12057 < c^26400
  abc : n^55199 < (a*b*c)^26400
  ab : n^28799 < (a*b)^26400
  ac : n^28799 < (a*c)^26400
  bc : n^28799 < (b*c)^26400

private theorem bounds {m : ℕ} (hm : Bad m) :
    Bounds m (top m 7 2) (top m 7 3) (top m 7 5) := by
  have hl := floor_of_bad hm
  obtain ⟨j,hij,hj,hb⟩ := hm
  obtain ⟨h2,h3,h5⟩ := strong_factors hl hij hj hb
  have ht (p : ℕ) : top m 7 p ≤ m := by
    obtain ⟨t,hk,hd⟩ := locate (by decide : 1 ≤ 7) m p
    exact (Nat.le_of_dvd (by omega : 0 < m-t) hd).trans (Nat.sub_le _ _)
  have hM := scaled_growth hl (mass_growth (by omega) hij hj hb)
  have hu : m^55199 < (top m 7 2 * top m 7 3 * top m 7 5)^26400 := by
    rw [mass, show indices 7 = {2,3,5} by decide +kernel] at hM
    simpa [mul_assoc] using hM
  have hx (p : ℕ) (hp : p.Prime) :=
    Nat.pow_le_pow_left (part_le (n:=m) (j:=j) (by omega) hp) 26400
  exact ⟨h2.trans_le (hx 2 Nat.prime_two),
    h3.trans_le (hx 3 Nat.prime_three), h5.trans_le (hx 5 (by decide)), hu,
    two_large (ht 5) hu, two_large (ht 3) (by simpa [mul_right_comm] using hu),
    two_large (ht 2) (by rw [mul_comm _ (top m 7 2), ← mul_assoc]; exact hu)⟩

private theorem lower {n m d a b c x y z : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : d ≤ m) (hdn : d ≤ n^2) (h : Bounds n a b c) (k : Bounds m x y z) :
    d^26400 < (min a x * min b y * min c z)^26400 := by
  have mixed {u v : ℕ} (hu : n^28799 < u^26400) (hv : m^12057 < v^26400) :
      d^26400 < (u*v)^26400 := by
    have hw : d^14343 ≤ n^28799 := by
      apply (Nat.pow_le_pow_left hdn _).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hn (by decide)
    rw [show 26400 = 14343+12057 by decide, pow_add d, mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt (hw.trans_lt hu) ((Nat.pow_le_pow_left hd _).trans_lt hv)
  have large {u v : ℕ} (hu : m^28799 < u^26400) (hv : n^12057 < v^26400) :
      d^26400 < (u*v)^26400 := by
    rw [mul_pow]
    have h₁ := (Nat.pow_le_pow_left hd 26400).trans
      (Nat.pow_le_pow_right hm (by decide : 26400 ≤ 28799))
    exact (h₁.trans_lt hu).trans_le
      (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt hv))
  rcases min_choice a x with h1 | h1 <;> rcases min_choice b y with h2 | h2 <;>
    rcases min_choice c z with h3 | h3 <;> rw [h1,h2,h3]
  · apply (Nat.pow_le_pow_left hdn _).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hn (by decide : 2*26400 ≤ 55199)).trans_lt h.abc
  · exact mixed h.ab k.singleC
  · rw [mul_right_comm]
    exact mixed h.ac k.singleB
  · rw [mul_assoc, mul_comm]
    exact large k.bc h.singleA
  · rw [mul_assoc, mul_comm]
    exact mixed h.bc k.singleA
  · rw [mul_right_comm]
    exact large k.ac h.singleB
  · exact large k.ab h.singleC
  · exact ((Nat.pow_le_pow_left hd 26400).trans
      (Nat.pow_le_pow_right hm (by decide : 26400 ≤ 55199))).trans_lt k.abc

private theorem common_power {p n m t : ℕ} (hp : p.Prime) (ht : t ≤ n) (hnm : n < m)
    (hd : top n 7 p ∣ n-t) (he : top m 7 p ∣ m-t) :
    min (top n 7 p) (top m 7 p) ∣ m-n := by
  have hu : min (top n 7 p) (top m 7 p) = p ^ min (depth n 7 p) (depth m 7 p) := by
    unfold top
    rcases le_total (depth n 7 p) (depth m 7 p) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.pos h)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.pos h)]
  rw [hu, show m-n = m-t-(n-t) by omega]
  exact Nat.dvd_sub ((pow_dvd_pow _ (min_le_right _ _)).trans he)
    ((pow_dvd_pow _ (min_le_left _ _)).trans hd)

private theorem coprime {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (min (top n 7 p) (top m 7 p)).Coprime (min (top n 7 q) (top m 7 q)) := by
  rcases min_choice (top n 7 p) (top m 7 p) with h | h <;>
    rcases min_choice (top n 7 q) (top m 7 q) with k | k <;>
    rw [h,k] <;> exact ((Nat.coprime_primes hp hq).mpr hne).pow _ _

def AtSlots (n a b c : ℕ) : Prop :=
  top n 7 2 ∣ n-a ∧ top n 7 3 ∣ n-b ∧ top n 7 5 ∣ n-c

theorem gap_of_slots {n m a b c : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hs : AtSlots n a b c) (ht : AtSlots m a b c) :
    n^2 < m-n := by
  have hd2 := common_power Nat.prime_two ha hnm hs.1 ht.1
  have hd3 := common_power Nat.prime_three hb hnm hs.2.1 ht.2.1
  have hd5 := common_power (by decide : Nat.Prime 5) hc hnm hs.2.2 ht.2.2
  have h23 := coprime (n:=n) (m:=m) Nat.prime_two Nat.prime_three (by decide)
  have h25 := coprime (n:=n) (m:=m) Nat.prime_two (by decide : Nat.Prime 5) (by decide)
  have h35 := coprime (n:=n) (m:=m) Nat.prime_three (by decide : Nat.Prime 5) (by decide)
  have hd := (h25.mul_left h35).mul_dvd_of_dvd_of_dvd (h23.mul_dvd_of_dvd_of_dvd hd2 hd3) hd5
  by_contra! hle
  have hn0 : 0 < n := (pow_pos (by decide : 0 < 2) _).trans_le (floor_of_bad hn)
  have hl := lower hn0 (hn0.trans hnm) (Nat.sub_le m n) hle (bounds hn) (bounds hm)
  exact (not_le_of_gt hl) (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) hd) _)

end Erdos699.Seven
