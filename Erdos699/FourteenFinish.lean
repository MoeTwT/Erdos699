module

public import Erdos699.FourteenTree

/-! Combining the weighted divisibility estimate and an upper bound on peak levels. -/

@[expose] public section
namespace Erdos699.Peaks.Fourteen
open Slots Finset

private theorem separate {n H d D B Z : ℕ} (hn : 2^H ≤ n) (hn' : 1 < n)
    (hgap : B*d < H*(D*d-Z)) (h : n^(D*d) ≤ (2^B)^d * n^Z) : False := by
  have hz : Z ≤ D*d := by
    by_contra! hz
    rw [Nat.sub_eq_zero_of_le hz.le, Nat.mul_zero] at hgap
    exact Nat.not_lt_zero _ hgap
  have hlt : (2^B)^d < n^(D*d-Z) := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hgap).trans_le
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hn _)
  have h' := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by omega : 0 < n) Z)
  rw [← pow_add, Nat.sub_add_cancel hz] at h'
  exact (not_le_of_gt h') h

private theorem scale {n H d D B Z : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^H ≤ n) (hn14 : 14 ≤ n)
    (hgap : B*d < H*(D*d-Z))
    (hs : (∑ p ∈ indices 14, m (pos p) * Nat.clog n ((top n 14 p)^d)) ≤ Z)
    (hw : n^D ≤ 2^B * ∏ p ∈ indices 14, top n 14 p ^ m (pos p)) : False := by
  have hn' : 1 < n := by omega
  have hu : (∏ p ∈ indices 14, top n 14 p ^ m (pos p))^d ≤ n^Z := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) hs)
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (m (pos p)), pow_mul, Nat.mul_comm (m (pos p)), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn' _) _
  apply separate hn hn' hgap
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hw d).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu)

set_option exponentiation.threshold 1000000000 in
theorem high_of_weight {n D B Z : ℕ} {pos m : ℕ → ℕ}
    (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n)
    (hgap : B*1000000 < 50000000*(D*1000000-Z))
    (hs : (∑ p ∈ indices 14, m (pos p) * Nat.clog n ((top n 14 p)^1000000)) ≤ Z)
    (hw : n^D ≤ 2^B * ∏ p ∈ indices 14, top n 14 p ^ m (pos p)) : False :=
  scale hn hn14 hgap hs hw

end Erdos699.Peaks.Fourteen
