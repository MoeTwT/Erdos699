module

public import Erdos699.TenGraph
public import Erdos699.TenPositions
public import Erdos699.TenRamp

/-! Contradicting the ramp bound in the infinite range. -/

@[expose] public section
namespace Erdos699.Peaks.Ten
open Slots Finset

set_option exponentiation.threshold 3000000 in
theorem high {n j : ℕ} (hij : 10 < j) (hj : j ≤ n / 2) (hn : 2^524288 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 10 ≤ p ∧ p ∣ Nat.gcd (n.choose 10) (n.choose j) := by
  have hn1 : 1 < n := lt_of_lt_of_le (by decide +kernel) hn
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 10) n p
  have hw := weighted (by omega) ht hd (caps hn)
  let S := ∑ p ∈ indices 10, (12-pos p)*level n 10 p
  have hs : S + 20 ≤ 33*2400 := hw
  have hm : (∏ p ∈ indices 10, top n 10 p^(12-pos p))^2400 ≤ n^S := by
    unfold S
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (12-pos p), pow_mul, Nat.mul_comm (12-pos p), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn1 _) _
  have hc : (2^1000)^2400 ≤ n^5 :=
    (show (2^1000)^2400 ≤ (2^524288)^5 by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)).trans (Nat.pow_le_pow_left hn _)
  by_contra hbad
  have hlow := ramp hij hj ht hd hbad
  have hu : n^(33*2400) ≤ n^(5+S) := by
    rw [pow_mul, pow_add]
    exact (Nat.pow_le_pow_left hlow 2400).trans (by rw [mul_pow]; exact Nat.mul_le_mul hc hm)
  exact (not_lt_of_ge hu) (Nat.pow_lt_pow_right hn1 (by omega))

end Erdos699.Peaks.Ten
