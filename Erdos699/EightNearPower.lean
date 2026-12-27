module

public import Mathlib

/-!
# Valuation of a prime power translated by one of its small multiples
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

private theorem power_growth {d : ℕ} (hd : 4096 ≤ d) :
    (2^80 * d)^25 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hs : 4096 * (2^80 * (d+1)) ≤ 4097 * (2^80 * d) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4096^25 by decide)
    calc
      4096^25 * (2^80 * (d+1))^25 ≤ 4097^25 * (2^80*d)^25 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hs _
      _ ≤ (4096^25 * 2) * 2^d := Nat.mul_le_mul (by decide) ih
      _ = 4096^25 * 2^(d+1) := by rw [mul_assoc,← pow_succ']

private theorem power_linear {a q f k B : ℕ}
    (ha : 1 < a) (ha7 : a ≤ 7^12) (hq : q.Prime) (hqa : q ∣ a-1) (hnd : ¬ q ∣ a)
    (hf : 0 < f) (hf7 : f ≤ 7) (hk : 0 < k)
    (hB : q^B ∣ f*(a^(2*k)-1)) : q^B ≤ 2^80*k := by
  have hn : 0 < 2*k := by omega
  have hm : 0 < a^(2*k)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha hn.ne')
  have hv := (Nat.pow_dvd_iff_le_multiplicity hq.ne_one (Nat.mul_pos hf hm).ne').mp hB
  rw [multiplicity_mul hq.prime
    (Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, Nat.mul_pos hf hm⟩)] at hv
  have hu : B ≤ multiplicity q f +
      (multiplicity q (a+1) + multiplicity q (a-1) + multiplicity q (2*k)) := by
    rcases hq.eq_two_or_odd with he|ho
    · subst q
      have h := Nat.multiplicity_pow_two_sub_one ha hnd hn.ne' (even_two_mul k)
      omega
    · let _ : Fact q.Prime := ⟨hq⟩
      have h := Nat.multiplicity_pow_sub_pow (Nat.odd_iff.mpr ho) ha hqa hnd hn.ne'
      rw [one_pow] at h
      omega
  have hl (m : ℕ) (h : 0 < m) : q ^ multiplicity q m ≤ m :=
    Nat.le_of_dvd h (pow_multiplicity_dvd _ _)
  calc
    q^B ≤ q^(multiplicity q f +
        (multiplicity q (a+1)+multiplicity q (a-1)+multiplicity q (2*k))) :=
      Nat.pow_le_pow_right hq.pos hu
    _ = q^multiplicity q f * ((q^multiplicity q (a+1)*q^multiplicity q (a-1)) *
        q^multiplicity q (2*k)) := by rw [pow_add,pow_add,pow_add]
    _ ≤ 7 * (((7^12+1)*7^12) * (2*k)) :=
      Nat.mul_le_mul ((hl _ hf).trans hf7)
        (Nat.mul_le_mul (Nat.mul_le_mul ((hl _ (by omega : 0 < a+1)).trans (by omega))
          ((hl _ (by omega : 0 < a-1)).trans (by omega))) (hl _ hn))
    _ ≤ 2^80*k := by omega

private theorem power_degree {p c d t N : ℕ} (hN : 12300 < N) (hp : p ≤ 7)
    (hc : c ≤ 7) (ht : t ≤ 7) (hn : 2^N ≤ c*p^d+t) : 4096 ≤ d := by
  by_contra! hd
  have hu : c*p^d+t ≤ (2^3)*(2^3)^d+7 :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)) ht
  rw [← pow_mul,← pow_add] at hu
  have ha : 2^(3+3*d) ≤ (2:ℕ)^12299 := Nat.pow_le_pow_right (by decide) (by omega)
  have h7 : 7 ≤ (2:ℕ)^12299 := by
    exact le_trans (by decide : 7 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) (by decide))
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hN
  rw [show (2:ℕ)^12300 = 2^12299+2^12299 by rw [show 12300=12299+1 by decide,pow_succ];omega] at hlt
  omega

private theorem divides_square_minus {z : ℕ} (_hz : 1 ≤ z) :
    z^2-1 = (z-1)*(z+1) := by
  rw [Nat.sub_mul,one_mul, Nat.mul_add, Nat.mul_one, pow_two]
  omega

theorem near_power_bound {n p q c d t s u B : ℕ}
    (hn : 2^100000000 ≤ n) (hp : p.Prime) (hp7 : p ≤ 7) (hq : q.Prime)
    (hq7 : q ≤ 7) (hpq : p ≠ q) (he : n = c*p^d+t)
    (ht : t ≤ 7) (hs : s ≤ 7) (hc : 0 < c)
    (hu : u ≤ 2) (hgap : s = t+c*p^u ∨ t = s+c*p^u)
    (hB : q^B ∣ n-s) : (q^B)^25 ≤ n := by
  have hf : 0 < c*p^u := Nat.mul_pos hc (pow_pos hp.pos _)
  have hf7 : c*p^u ≤ 7 := by omega
  have hc7 := (Nat.le_mul_of_pos_right c (pow_pos hp.pos u)).trans hf7
  have hd := power_degree (d:=d) (by decide : 12300 < 100000000) hp7 hc7 ht (hn.trans_eq he)
  clear hn
  have hk : 0 < d-u := by omega
  have hz : 1 ≤ p^(d-u) := pow_pos hp.pos _
  have hw : n = c*p^u*p^(d-u)+t := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),he]
  have hf2 : q^B ∣ c*p^u*((p^(d-u))^2-1) := by
    rw [divides_square_minus hz]
    rcases hgap with h|h
    · rw [← mul_assoc]
      refine dvd_mul_of_dvd_left (hB.trans (dvd_of_eq ?_)) _
      rw [Nat.mul_sub,Nat.mul_one]
      omega
    · rw [Nat.mul_left_comm]
      refine dvd_mul_of_dvd_right (hB.trans (dvd_of_eq ?_)) _
      rw [Nat.mul_add,Nat.mul_one]
      omega
  have hf3 : q^B ∣ c*p^u*((p^12)^(2*(d-u))-1) := by
    refine hf2.trans (Nat.mul_dvd_mul_left _ ?_)
    rw [← pow_mul, ← pow_mul]
    apply (Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt).mpr
    exact ⟨12,by ring⟩
  have hqa : q ∣ p^12-1 := by
    have ha : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    have hb : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first | decide | contradiction
  have hnd : ¬q ∣ p^12 := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
  have hl := power_linear (one_lt_pow₀ hp.one_lt (by decide : 12 ≠ 0))
    (Nat.pow_le_pow_left hp7 _) hq hqa hnd hf hf7 hk hf3
  calc
    (q^B)^25 ≤ (2^80*d)^25 := Nat.pow_le_pow_left
      (hl.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))) _
    _ ≤ 2^d := power_growth hd
    _ ≤ p^d := Nat.pow_le_pow_left hp.two_le _
    _ ≤ c*p^d := Nat.le_mul_of_pos_left _ hc
    _ ≤ n := he.symm ▸ Nat.le_add_right _ _

end Erdos699.Peaks.Eight
