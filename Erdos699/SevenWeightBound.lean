module

public import Erdos699.TenTail
import all Erdos699.SevenRamp

/-!
# A weighted comparison for column seven

All nonmaximal contributions from small primes are bounded by powers of
lcm(1,…,6). Large prime powers are supplied by an auxiliary integer F.
The fixed factor 7^128 allows for the first layer lost to the denominator.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

private def weightedBlock (n : ℕ) (m : ℕ → ℕ) := ∏ s ∈ range 7, (n-s)^(m s)

private theorem weighted_cost {n p t M : ℕ} {m : ℕ → ℕ} (hp : p.Prime) (hn : 7 ≤ n)
    (ht : t < 7) (hd : top n 7 p ∣ n-t) (hm : ∑ s ∈ range 7, m s = M) :
    (weightedBlock n m).factorization p ≤ m t * depth n 7 p + M * Nat.log p 6 := by
  unfold weightedBlock
  rw [Nat.factorization_prod_apply (fun s hs =>
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n-s ≠ 0))]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ s ∈ range 7, ((if s = t then m t * depth n 7 p else 0) +
        m s * Nat.log p 6) := by
      apply sum_le_sum
      intro s hs
      by_cases h : s = t
      · subst s
        rw [ite_eq_left rfl]
        exact (Nat.mul_le_mul_left _ (le_sup (f := fun u => (n-u).factorization p) hs)).trans
          (Nat.le_add_right _ _)
      · rw [ite_eq_right h, zero_add]
        exact Nat.mul_le_mul_left _ (other hp hn ht hd (mem_range.mp hs) h)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hm]; simp [ht]

private def weightedToll (n M : ℕ) (pos m : ℕ → ℕ) :=
  7^128 * ∏ p ∈ indices 7, p^(m (pos p) * depth n 7 p + M * Nat.log p 6)

private theorem weighted_size {n F M : ℕ} {m pos : ℕ → ℕ}
    (hn : 14 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hF : 0 < F)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    weightedBlock n m ≤ F * weightedToll n M pos m := by
  have ha : 0 < weightedBlock n m :=
    prod_pos (fun s hs => pow_pos (by have := mem_range.mp hs; omega) _)
  have hpr : 0 < ∏ p ∈ indices 7, p^(m (pos p) * depth n 7 p + M * Nat.log p 6) :=
    prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  have hd' : 0 < weightedToll n M pos m := Nat.mul_pos (by decide) hpr
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_prime_le_iff_dvd ha.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hF.ne' hd'.ne', weightedToll,
    Nat.factorization_mul (by decide : (7:ℕ)^128 ≠ 0) hpr.ne']
  simp only [Finsupp.add_apply, E699Whole.prime_product_factorization (indices 7)
    (fun _ h => (mem_filter.mp h).2)]
  have hu := weighted_cost hp (by omega) (ht p) (hd p) hm
  by_cases h : p ∈ indices 7
  · rw [ite_eq_left h]
    exact hu.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have hpi : 7 ≤ p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    rw [Nat.log_of_lt (by omega : 6 < p), Nat.mul_zero, Nat.add_zero] at hu
    exact hu.trans (hv p (pos p) hp hpi (ht p) (hd p))

set_option maxRecDepth 10000 in
private theorem weighted_toll {n M : ℕ} {m pos : ℕ → ℕ} (hM : M ≤ 600) :
    weightedToll n M pos m ≤ 2^4000 * ∏ p ∈ indices 7, top n 7 p ^ m (pos p) := by
  unfold weightedToll top
  simp_rw [pow_add, Nat.mul_comm (m (pos _)) _, pow_mul]
  rw [prod_mul_distrib,
    Nat.mul_comm (∏ p ∈ indices 7, (p ^ depth n 7 p) ^ m (pos p)), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans (b := 7^128 * ∏ p ∈ indices 7, p^(600 * Nat.log p 6))
  · apply Nat.mul_le_mul_left
    apply prod_le_prod
    intro p hp
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (mem_filter.mp hp).2.pos (Nat.mul_le_mul_right _ hM)
  · decide +kernel

set_option exponentiation.threshold 20000000 in
theorem weight_bound_budget {n F D M B C T : ℕ} {m pos : ℕ → ℕ}
    (hn : 2^524288 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hM : M ≤ 600)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D)
    (hB : 600+B+4000 ≤ C) (hC : C*2400 ≤ 524288*T)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    M*2400 ≤ T + D*2400 + ∑ p ∈ indices 7, m (pos p) * Ten.level n 7 p := by
  have hn14 : 14 ≤ n := le_trans (by decide +kernel) hn
  have hn1 : 1 < n := by omega
  let S := ∑ p ∈ indices 7, m (pos p)*Ten.level n 7 p
  let U := ∏ p ∈ indices 7, top n 7 p ^ m (pos p)
  have h1 : n^M ≤ 2^M * weightedBlock n m := by
    rw [← hm, weightedBlock, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have hl : n^M ≤ 2^C * n^D * U := by
    calc
      _ ≤ 2^M * (F * weightedToll n M pos m) :=
        h1.trans (Nat.mul_le_mul_left _ (weighted_size hn14 hm hF hv ht hd))
      _ ≤ 2^600 * ((2^B * n^D) * (2^4000 * U)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hM) (Nat.mul_le_mul
          hb (weighted_toll hM))
      _ = (2^600 * 2^B * 2^4000) * n^D * U := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) hB))
  have hu : U^2400 ≤ n^S := by
    unfold S U
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (m (pos p)), pow_mul, Nat.mul_comm (m (pos p)), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn1 _) _
  have hc : (2^C)^2400 ≤ n^T :=
    (show (2^C)^2400 ≤ (2^524288)^T by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hC).trans (Nat.pow_le_pow_left hn T)
  apply (Nat.pow_le_pow_iff_right hn1).mp
  rw [pow_mul, pow_add, pow_add, pow_mul]
  apply (Nat.pow_le_pow_left hl 2400).trans
  rw [mul_pow, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hu

theorem weight_bound_wide {n F D M B : ℕ} {m pos : ℕ → ℕ}
    (hn : 2^524288 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hM : M ≤ 600)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D) (hB : B ≤ 512)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    M*2400 ≤ 24 + D*2400 + ∑ p ∈ indices 7, m (pos p) * Ten.level n 7 p := by
  exact weight_bound_budget (C := 5200) hn hm hM hF hb (by omega) (by decide) hv ht hd

theorem weight_bound {n F D M : ℕ} {m pos : ℕ → ℕ}
    (hn : 2^524288 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hM : M ≤ 600)
    (hF : 0 < F) (hb : F ≤ 2^64 * n^D)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    M*2400 ≤ 24 + D*2400 + ∑ p ∈ indices 7, m (pos p) * Ten.level n 7 p := by
  exact weight_bound_wide hn hm hM hF
    hb (by decide) hv ht hd

end Erdos699.Seven
