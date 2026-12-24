module

public import Erdos699.SevenFactors
public import Erdos699.SevenInitial

/-!
# Spacing at a fixed triple of positions

For each of the three primes take the smaller of its two powers in
two rows. Two of these minima are attained in the same row. That pair
alone contributes more than n^(13/12), and the third power contributes
more than n^(1/3), where n denotes the smaller row.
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
    (h : n^25 < (a*b*c)^12) : n^13 < (a*b)^12 := by
  by_contra! hle
  rw [mul_pow] at h
  exact (not_le_of_gt h) ((Nat.mul_le_mul hle (Nat.pow_le_pow_left hc _)).trans_eq
    (pow_add n 13 12).symm)

private structure Bounds (n a b c : ℕ) : Prop where
  a3 : n < a^3
  b3 : n < b^3
  c3 : n < c^3
  ab : n^13 < (a*b)^12
  ac : n^13 < (a*c)^12
  bc : n^13 < (b*c)^12

private theorem bounds {n m : ℕ} (hm : Bad m) (hle : n ≤ m) :
    Bounds n (top m 7 2) (top m 7 3) (top m 7 5) := by
  have hl := floor_of_bad hm
  obtain ⟨j,hij,hj,hb⟩ := hm
  obtain ⟨h2,h3,h5⟩ := factors hl hij hj hb
  have hf : 2^1260 ≤ m := le_trans (by decide +kernel) hl
  have ht (p : ℕ) : top m 7 p ≤ m := by
    obtain ⟨t,hk,hd⟩ := locate (by decide : 1 ≤ 7) m p
    exact (Nat.le_of_dvd (by omega : 0 < m-t) hd).trans (Nat.sub_le _ _)
  have hM : m^25 < (mass m 7)^12 := by
    have hh := Nat.pow_lt_pow_left (mass_growth (by omega) hij hj hb) (by decide : 12 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hh
    have h : m * (m^25)^11 < m * ((mass m 7)^12)^11 := by
      rw [← pow_mul, ← pow_mul, ← pow_succ']
      exact hh.trans_le (Nat.mul_le_mul_right _ hf)
    exact (Nat.pow_lt_pow_iff_left (by decide : 11 ≠ 0)).mp
      (Nat.lt_of_mul_lt_mul_left h)
  have hu : m^25 < (top m 7 2 * top m 7 3 * top m 7 5)^12 := by
    rw [mass, show indices 7 = {2,3,5} by decide +kernel] at hM
    simpa [mul_assoc] using hM
  have hw := Nat.pow_le_pow_left hle 13
  have hx (p : ℕ) (hp : p.Prime) :=
    Nat.pow_le_pow_left (part_le (n:=m) (j:=j) (by omega) hp) 3
  exact ⟨hle.trans_lt (h2.trans_le (hx 2 Nat.prime_two)),
    hle.trans_lt (h3.trans_le (hx 3 Nat.prime_three)),
    hle.trans_lt (h5.trans_le (hx 5 (by decide))),
    hw.trans_lt (two_large (ht 5) hu),
    hw.trans_lt (two_large (ht 3) (by simpa [mul_right_comm] using hu)),
    hw.trans_lt (two_large (ht 2) (by rw [mul_comm _ (top m 7 2), ← mul_assoc]; exact hu))⟩

private theorem combine {n a b c : ℕ} (hab : n^13 < (a*b)^12) (hc : n < c^3) :
    n^17 < (a*b*c)^12 := by
  have hc' := Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)
  rw [← pow_mul] at hc'
  rw [show 17 = 13+4 by decide, pow_add, mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_lt hab hc'

private theorem lower {n a b c x y z : ℕ} (h : Bounds n a b c) (k : Bounds n x y z) :
    n^17 < (min a x * min b y * min c z)^12 := by
  have ha : n < (min a x)^3 := by
    rcases min_choice a x with he | he
    · rw [he]; exact h.a3
    · rw [he]; exact k.a3
  have hb : n < (min b y)^3 := by
    rcases min_choice b y with he | he
    · rw [he]; exact h.b3
    · rw [he]; exact k.b3
  have hc : n < (min c z)^3 := by
    rcases min_choice c z with he | he
    · rw [he]; exact h.c3
    · rw [he]; exact k.c3
  rcases min_choice a x with h1 | h1 <;> rcases min_choice b y with h2 | h2
  · rw [h1,h2]
    exact combine h.ab hc
  · rcases min_choice c z with h3 | h3
    · rw [h1,h3,mul_right_comm]
      exact combine h.ac hb
    · rw [h2,h3,mul_assoc,mul_comm]
      exact combine k.bc ha
  · rcases min_choice c z with h3 | h3
    · rw [h2,h3,mul_assoc,mul_comm]
      exact combine h.bc ha
    · rw [h1,h3,mul_right_comm]
      exact combine k.ac hb
  · rw [h1,h2]
    exact combine k.ab hc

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
    n^17 < (m-n)^12 := by
  have hd2 := common_power Nat.prime_two ha hnm hs.1 ht.1
  have hd3 := common_power Nat.prime_three hb hnm hs.2.1 ht.2.1
  have hd5 := common_power (by decide : Nat.Prime 5) hc hnm hs.2.2 ht.2.2
  have h23 := coprime (n:=n) (m:=m) Nat.prime_two Nat.prime_three (by decide)
  have h25 := coprime (n:=n) (m:=m) Nat.prime_two (by decide : Nat.Prime 5) (by decide)
  have h35 := coprime (n:=n) (m:=m) Nat.prime_three (by decide : Nat.Prime 5) (by decide)
  have hd := (h25.mul_left h35).mul_dvd_of_dvd_of_dvd (h23.mul_dvd_of_dvd_of_dvd hd2 hd3) hd5
  exact (lower (bounds hn le_rfl) (bounds hm hnm.le)).trans_le
    (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) hd) _)

end Erdos699.Seven
