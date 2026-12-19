/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.SlotHigh
public import Erdos699.SlotMiddle
public import Erdos699.SlotEarly
public import Erdos699.AsymEarly
public import Erdos699.PadeColumns

/-!
# Complete columns 12 and 15

The dyadic middle segment uses a saving of four thirds. Above that
segment we retain the locations of the largest small prime powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Slots
open E699Whole Finset

def coeff (i : ℕ) : ℕ := if i = 12 then 1 else 2

set_option exponentiation.threshold 1000000 in
theorem four_thirds {n i : ℕ} (hi : i = 12 ∨ i = 15) (hn : 16384 ≤ n)
    (hu : n < 2^147456) :
    (coeff i * total n i)^3 ≤ n ^ (3*(indices i).card - 4) := by
  rcases hi with rfl | rfl
  · exact SlotCRT.middle (j := 12) (c := 0) (d := 4) (ps := [2,3,5,7,11])
      le_rfl (by decide +kernel) hn hu
  · exact SlotCRT.middle (j := 15) (c := 1) (d := 4) (ps := [2,3,5,7,11,13])
      le_rfl (by decide +kernel) hn hu

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem middle_columns {n i j : ℕ} (hi : i = 12 ∨ i = 15) (hn : 16384 ≤ n)
    (hu : n < 2^147456)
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
  let U : ℕ := (coeff i) ^ m
  have hok : 3*A ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      (3*P.card - 4)*m < D*3 ∧ 2*A = K*(K+1) := by
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨hD, hU, hm, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hle : L ≤ total n i := by
      apply prod_le_prod
      intro p hp
      exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    have hb : ((coeff i) * L)^3 ≤ n^(3*P.card-4) :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _).trans
        (four_thirds hi hn hu)
    apply (Nat.pow_lt_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      _ = (((coeff i) * L)^3)^m := by unfold U; rw [← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
      _ ≤ (n^(3*P.card-4))^m := Nat.pow_le_pow_left hb _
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
  exact small_size (by omega : 8192 ≤ n) (by omega : 1 ≤ i) (by omega) hD hU hL hg'

end Erdos699.Peaks.Slots

namespace Erdos699

set_option exponentiation.threshold 1000000 in
/-- The common-prime conjecture in columns 12 and 15. -/
theorem slot_columns {n i j : ℕ} (hi : i = 12 ∨ i = 15) (hij : i < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases lt_or_ge n 8192 with hn | hn
  · exact AsymEarly.early (by omega) (by omega) hij hj hn
  rcases lt_or_ge n 16384 with h | h
  · exact SlotEarly.early (by omega) (by omega) hij hj hn h
  rcases lt_or_ge n (2^147456) with hu | hu
  · exact Peaks.Slots.middle_columns hi h hu hij hj
  · exact Peaks.Slots.high_columns hi hij hj hu

end Erdos699
