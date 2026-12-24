/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.PadeColumns
public import Erdos699.SevenIntervals

/-!
# The finite-range factorial comparison at seven

Here the exponents exactly match. A factor of two from the interval
certificates supplies the strict inequality.
-/

@[expose] public section
namespace Erdos699.Peaks.SevenCRT
open E699Whole Finset

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem compare_middle {n i j : ℕ} (hi : i = 7) (hn : 8192 ≤ n)
    (hcrt : (2 * total n i)^3 ≤ n^(3*(indices i).card - 3))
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
  let U : ℕ := 63
  have hok : 3*A ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      2*A = K*(K+1) := by
    subst i; decide +kernel
  obtain ⟨hD, hU, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hle : L ≤ total n i := by
      apply prod_le_prod
      intro p hp
      exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    have hpos : 0 < L := prod_pos (fun p hp => pow_pos (mem_filter.mp hp).2.pos _)
    have hb : 2 * L ≤ n^2 := by
      apply (Nat.mul_le_mul_left _ hle).trans
      apply (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
      simpa only [← pow_mul, show 3*(indices i).card - 3 = 2*3 by
        subst i; decide +kernel] using hcrt
    calc
      _ < 2^m * L^m := Nat.mul_lt_mul_of_pos_right (by subst i; decide +kernel) (pow_pos hpos _)
      _ = (2 * L)^m := (mul_pow _ _ _).symm
      _ ≤ (n^2)^m := Nat.pow_le_pow_left hb _
      _ = _ := by rw [← pow_mul]; congr 1; subst i; decide +kernel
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
    have hl := log_peak (by omega : 7 ≤ n) hp (by omega : 1 ≤ i) (by omega)
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have hg' := PowerSieve.clipped_factorial_gain hij (by omega : 2*j ≤ n)
    (by unfold K; omega : K < i) (by unfold m K; omega : m + i ≤ 3*K+1) hA (peak n)
    (peak_le (by omega))
    (fun _ hp _ hd hc => carry_peak (by omega) (by omega : i ≤ 7) hp hd hc) f g hf
    (by intro q _ h; unfold f; rw [ite_eq_right h]; exact min_le_right _ _) hg hbad
  exact small_size (by omega : 8192 ≤ n) (by omega : 1 ≤ i) (by omega) hD hU hL hg'

end Erdos699.Peaks.SevenCRT
