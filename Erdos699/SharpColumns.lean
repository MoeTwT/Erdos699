/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.SharpTail
public import Erdos699.SharpIntervals
public import Erdos699.PadeColumns

/-!
# The complete columns 23, 26 and 32

A uniform two-thirds saving on the product of the relevant prime powers
gives a strictly positive degree gap in the weighted factorial comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Sharp
open E699Whole Finset

set_option exponentiation.threshold 100000 in
theorem two_thirds_saving {n i : ℕ} (hi : 23 ≤ i) (hn : 8192 ≤ n) :
    (1600 * total n i)^3 ≤ n ^ (3*(indices i).card - 2) := by
  rcases lt_or_ge n (2^32768) with h | h
  · exact SharpCRT.bound hi hn h
  · exact tail hi h

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem comparison {n i j : ℕ} (hi : i = 23 ∨ i = 26 ∨ i = 32) (hn : 8192 ≤ n)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  let K := 2*i/3
  let m := 3*K+1-i
  let A := K*(K+1)/2
  let D := i*m-3*A
  let P := indices i
  let f (q : ℕ) := if i%q = 0 then m else
    min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
  let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
  let B := ∏ p ∈ P, p ^ g p
  let L := ∏ p ∈ P, p ^ Nat.log p (peak n p)
  let U : ℕ := 1600 ^ m
  have hok : 3*A ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      (3*P.card - 2)*m < D*3 ∧ 2*A = K*(K+1) := by
    rcases hi with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hD, hU, hm, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hle : L ≤ total n i := by
      apply prod_le_prod
      intro p hp
      exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    have hb : (1600 * L)^3 ≤ n^(3*P.card-2) :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _).trans
        (two_thirds_saving (by omega : 23 ≤ i) hn)
    apply (Nat.pow_lt_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      _ = ((1600 * L)^3)^m := by unfold U; rw [← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
      _ ≤ (n^(3*P.card-2))^m := Nat.pow_le_pow_left hb _
      _ < _ := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_lt_pow_right (by omega) hm
  by_contra hbad
  have hf : ∀ q, f q ≤ m := by
    intro q
    unfold f
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hg (p : ℕ) (hp : p.Prime) (_ : p < i) :
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p (peak n p)+1), f (p^d) := by
    unfold g
    rw [← List.sum_toFinset (fun d => f (p^d)) (List.nodup_range' 1 (by decide)),
      List.toFinset_range'_1]
    have hl := log_peak (by omega : 34 ≤ n) hp (by omega : 1 ≤ i) (by omega)
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have hg' := PowerSieve.clipped_factorial_gain hij (by omega : 2*j ≤ n)
    (by unfold K; omega : K < i) (by unfold m K; omega : m + i ≤ 3*K+1) hA (peak n)
    (peak_le (by omega))
    (fun _ hp _ hd hc => carry_peak (by omega) (by omega : i ≤ 34) hp hd hc) f g hf
    (by intro q _ h; unfold f; rw [ite_eq_right h]; exact min_le_right _ _) hg hbad
  exact small_size hn (by omega : 1 ≤ i) (by omega) hD hU hL hg'

end Erdos699.Peaks.Sharp

namespace Erdos699

/-- The common-prime conjecture in columns 23, 26 and 32. -/
theorem sharp_columns {n i j : ℕ} (hi : i = 23 ∨ i = 26 ∨ i = 32) (hij : i < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases lt_or_ge n 8192 with hn | hn
  · exact PowerSieve.early (by omega) (by omega) hij hj hn
  · exact Peaks.Sharp.comparison hi hn hij hj

end Erdos699
