module

public import Erdos699.EightSoloPrimeAligned

/-!
# A joint bound for any two prefixes of aligned prime powers

The same interpolation loss of 3741000 is charged only once for
all selected factors, including when the two shifts have unequal length.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime
open Finset Aligned FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

def error (r : ℕ) := [0,106886,143885,220059,415667].getD r 0

private theorem weight_prefix {n x k a : ℕ} (hx : 8 ≤ x) (hxn : x ≤ n) (hk : k ≤ 4)
    (ha : ∀ s < k, a ≤ axis s) :
    n^(k*a) * axisPart n x axis ≤ prefixPart n x k ^ a * n^87 := by
  have hsum : ∑ s ∈ range 8, axis s = 87 := by decide +kernel
  have hf : (range 8).filter (· < k) = range k := by
    ext s
    simp only [mem_filter,mem_range]
    omega
  have hprod (f : ℕ → ℕ) : ∏ s ∈ range k, f s = ∏ s ∈ range 8, if s < k then f s else 1 := by
    rw [← prod_filter,hf]
  have hprod' : n^(k*a) = ∏ _s ∈ range k, n^a := by
    rw [prod_const,card_range,← pow_mul,Nat.mul_comm k]
  rw [hprod',hprod,axisPart,prefixPart,← prod_pow,hprod,← hsum,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro s hs
  have hle : part n x s ≤ n :=
    (Nat.le_of_dvd (by have := mem_range.mp hs; omega : 0 < x-s) (part_dvd n x s)).trans
      (by omega)
  by_cases h : s < k
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (ha s h)
    rw [hb,pow_add,pow_add,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle b))
  rw [ite_eq_right h,ite_eq_right h,one_mul,one_mul]
  exact Nat.pow_le_pow_left hle _

private theorem size {n j k l a r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hk : k ≤ r) (hl : l ≤ r) (hr' : r ≤ 4)
    (ha : ∀ s < r, a ≤ axis s) (he : 3741000 ≤ error r * a)
    (he' : error r ≤ (k+l)*1000000) :
    n^((k+l)*1000000 - error r) <
      (prefixPart n j k * prefixPart n (n-j) l)^1000000 := by
  have hn : 0 < n := by omega
  have H := Ord5102.paired_large hij hj hbad hr
  have h₁ := weight_prefix (n:=n) (x:=j) (by omega) (by omega) (hk.trans hr')
    (fun s hs => ha s (hs.trans_le hk))
  have h₂ := weight_prefix (n:=n) (x:=n-j) (by omega) (by omega) (hl.trans hr')
    (fun s hs => ha s (hs.trans_le hl))
  have h := Nat.mul_le_mul h₁ h₂
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (_ ^ a), ← pow_add, ← pow_add,
    ← Nat.add_mul, ← mul_pow] at h
  by_contra! hsmall
  have hu := Nat.pow_le_pow_left h 1000000
  rw [mul_pow, mul_pow (_ ^ a), ← pow_mul, ← pow_mul _ a,
    Nat.mul_comm a 1000000,pow_mul _ 1000000 a,← pow_mul n (87+87) 1000000] at hu
  apply (Nat.mul_lt_mul_of_pos_left H (pow_pos hn ((k+l)*a*1000000))).not_ge
  apply hu.trans
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall a)).trans
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right hn
  rw [Nat.sub_mul, Nat.mul_right_comm (k+l) a]
  have hmul := Nat.mul_le_mul_right a he'
  omega

theorem prefix_large {n j k l r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j)
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hk : k ≤ r) (hl : l ≤ r) (hr' : r ≤ 4) (hp : 0 < k+l) :
    n^((k+l)*1000000 - error r) <
      (prefixPart n j k * prefixPart n (n-j) l)^1000000 := by
  have h : 0 < r := by omega
  have ha : ∀ s < r, axis (r-1) ≤ axis s := by
    interval_cases r <;> intro s hs <;> interval_cases s <;> decide +kernel
  exact size hij hj hbad hr hk hl hr' ha
    (by interval_cases r <;> decide +kernel)
    (by have hv : error r ≤ 1000000 := by interval_cases r <;> decide +kernel
        omega)

end Erdos699.Peaks.Eight.SoloPrime
