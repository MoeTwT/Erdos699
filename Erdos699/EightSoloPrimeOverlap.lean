module

public import Erdos699.EightSoloPrimeSize

/-!
# A large divisor common to both aligned products

The least common multiple of the products divides the eighth
coefficient and is coprime to the central gcd. Thus the excess in
the product estimate survives in the intersection, on large primes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime
open Finset Aligned

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

def overlap (n j k l : ℕ) := Nat.gcd (prefixPart n j k) (prefixPart n (n-j) l)

theorem overlap_dvd {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (hk : k ≤ 4) :
    overlap n j k l ∣ n.choose 8 :=
  (Nat.gcd_dvd_left _ _).trans (prefix_to_eight hij (by omega) hk)

theorem overlap_coprime {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j) (hk : k ≤ 4) :
    (overlap n j k l).Coprime (n.choose j) := by
  have hc := (prefix_coprime hij (by omega) hk hbad).of_dvd_left
    (show overlap n j k l ∣ prefixPart n j k from Nat.gcd_dvd_left _ _)
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left ha)
    (Nat.dvd_gcd (ha.trans (overlap_dvd hij hj hk)) hb)

theorem lcm_dvd_product (a b : ℕ) : Nat.lcm a b ∣ a*b :=
  Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)

theorem prefixes_bound {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hk : k ≤ 4) (hl : l ≤ 4) :
    prefixPart n j k * prefixPart n (n-j) l * G n j ≤ overlap n j k l * n^8 := by
  let A := prefixPart n j k
  let B := prefixPart n (n-j) l
  have hd : Nat.lcm A B ∣ n.choose 8 := Nat.lcm_dvd
    (prefix_to_eight hij (by omega) hk) (prefix_to_eight (by omega) (by omega) hl)
  have hc : (Nat.lcm A B).Coprime (G n j) := Nat.Coprime.of_dvd_left
    (lcm_dvd_product A B) (Nat.coprime_mul_iff_left.mpr
      ⟨prefix_coprime hij (by omega) hk hbad, prefix_coprime (by omega) (by omega) hl hbad⟩)
  have hu := (Nat.le_of_dvd (Nat.choose_pos (by omega : 8 ≤ n))
    (hc.mul_dvd_of_dvd_of_dvd hd (Nat.gcd_dvd_left _ _))).trans (Nat.choose_le_pow n 8)
  rw [← Nat.gcd_mul_lcm A B, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hu

theorem overlap_large {n j k l r S : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hk : k ≤ r) (hl : l ≤ r) (hr' : r ≤ 4) (hp : 0 < k+l)
    (hS : S + 8000000 + error r ≤ (k+l)*1000000 + 2764900) :
    n^S < (56 * overlap n j k l)^1000000 := by
  have hG : n^2764900 < (56 * G n j)^1000000 := by
    have H := Residual.gcd8_sharp hij hj hbad (Or.inr (Or.inl hr))
    rw [hr] at H
    exact H
  have hP := prefix_large hij hj hbad hr hk hl hr' hp
  have h := Nat.mul_lt_mul_of_lt_of_lt hP hG
  have hu := prefixes_bound hij hj hbad (hk.trans hr') (hl.trans hr')
  apply Nat.lt_of_mul_lt_mul_right (a:=n^8000000)
  rw [← pow_add]
  apply (Nat.pow_le_pow_right (by omega : 0 < n)
    (show S + 8000000 ≤ (k+l)*1000000-error r + 2764900 by omega)).trans_lt
  rw [pow_add]
  apply h.trans_le
  rw [← mul_pow,show 8000000 = 8*1000000 by decide,pow_mul n 8,← mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_left_comm,Nat.mul_assoc 56 (overlap n j k l)]
  exact Nat.mul_le_mul_left _ hu

theorem square_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^2349233 < (56 * overlap n j 4 4)^1000000 :=
  overlap_large (r:=4) hij hj hbad hr le_rfl le_rfl le_rfl (by decide) (by decide +kernel)

end Erdos699.Peaks.Eight.SoloPrime
