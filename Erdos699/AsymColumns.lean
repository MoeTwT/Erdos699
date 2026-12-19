/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.AsymGraph11
public import Erdos699.AsymGraph13
public import Erdos699.AsymGraph18
public import Erdos699.AsymGraph20
public import Erdos699.AsymMiddle
public import Erdos699.AsymEarly
public import Erdos699.PadeColumns

/-!
# Complete columns from asymmetric Padé bounds

The finite CRT argument and the large-height argument have matching
conclusions. At several indices the exponents tie exactly. In those cases
one unit of slack in the checked factorial coefficient gives strictness.
-/

@[expose] public section
namespace Erdos699.Peaks.Asym
open E699Whole Finset

def coeff (i : ℕ) : ℕ := if i < 16 then 3 else if i < 20 then 6 else 9

def saving (i : ℕ) : ℕ :=
  if i < 13 then 2 else if i < 18 then 3 else if i < 20 then 4 else 5

set_option exponentiation.threshold 100000 in
theorem growth {n i : ℕ} (hi : 11 ≤ i) (hn : 8192 ≤ n) :
    (2^(coeff i) * total n i)^3 ≤ n ^ (3*(indices i).card - saving i) := by
  rcases lt_or_ge i 13 with h11 | hi13
  · have hc : coeff i = 3 := by unfold coeff; split_ifs <;> omega
    have hd : saving i = 2 := by unfold saving; split_ifs <;> omega
    rw [hc,hd]
    rcases lt_or_ge n (2^32768) with h | h
    · exact AsymCRT.middle (j := 11) (ps := [2, 3, 5, 7]) (by omega) (by decide +kernel) hn h
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2^3 ≤ 512)) _).trans
        (tail11 (by omega) h)
  rcases lt_or_ge i 16 with h13 | hi16
  · have hc : coeff i = 3 := by unfold coeff; split_ifs <;> omega
    have hd : saving i = 3 := by unfold saving; split_ifs <;> omega
    rw [hc,hd]
    rcases lt_or_ge n (2^32768) with h | h
    · exact AsymCRT.middle (j := 13) (ps := [2, 3, 5, 7, 11]) (by omega) (by decide +kernel) hn h
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2^3 ≤ 512)) _).trans
        (tail13 (by omega) h)
  rcases lt_or_ge i 18 with h16 | hi18
  · have hc : coeff i = 6 := by unfold coeff; split_ifs <;> omega
    have hd : saving i = 3 := by unfold saving; split_ifs <;> omega
    rw [hc,hd]
    rcases lt_or_ge n (2^32768) with h | h
    · exact AsymCRT.middle (j := 16) (ps := [2, 3, 5, 7, 11, 13]) (by omega) (by decide +kernel) hn h
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2^6 ≤ 512)) _).trans
        (tail13 (by omega) h)
  rcases lt_or_ge i 20 with h18 | hi20
  · have hc : coeff i = 6 := by unfold coeff; split_ifs <;> omega
    have hd : saving i = 4 := by unfold saving; split_ifs <;> omega
    rw [hc,hd]
    rcases lt_or_ge n (2^32768) with h | h
    · exact AsymCRT.middle (j := 18) (ps := [2, 3, 5, 7, 11, 13, 17]) (by omega) (by decide +kernel) hn h
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2^6 ≤ 512)) _).trans
        (tail18 (by omega) h)
  · have h20 : 20 ≤ i := hi20
    have hc : coeff i = 9 := by unfold coeff; split_ifs <;> omega
    have hd : saving i = 5 := by unfold saving; split_ifs <;> omega
    rw [hc,hd]
    rcases lt_or_ge n (2^32768) with h | h
    · exact AsymCRT.middle (j := 20) (ps := [2, 3, 5, 7, 11, 13, 17, 19]) (by omega) (by decide +kernel) hn h
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2^9 ≤ 512)) _).trans
        (tail20 (by omega) h)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem comparison {n i j : ℕ} (hi : i = 11 ∨ i = 13 ∨ 16 ≤ i ∧ i ≤ 25) (hn : 8192 ≤ n)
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
  let U : ℕ := (2^(coeff i))^m - 1
  have hok : 3*A ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      (3*P.card - saving i)*m ≤ D*3 ∧ 2*A = K*(K+1) := by
    rcases hi with rfl | rfl | ⟨h₁,h₂⟩
    · decide +kernel
    · decide +kernel
    · have hi' : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
          i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
      rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hD, hU, hm, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hle : L ≤ total n i := by
      apply prod_le_prod
      intro p hp
      exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    have hb : (2^(coeff i) * L)^3 ≤ n^(3*P.card-saving i) :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _).trans
        (growth (by omega : 11 ≤ i) hn)
    have hpos : 0 < L := by
      apply prod_pos
      intro p hp
      exact pow_pos (mem_filter.mp hp).2.pos _
    have hu : U < (2^(coeff i))^m := by unfold U; exact Nat.sub_lt (by positivity) (by decide)
    apply (Nat.mul_lt_mul_of_pos_right hu (pow_pos hpos m)).trans_le
    rw [← mul_pow]
    apply (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      _ = ((2^(coeff i) * L)^3)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m]
      _ ≤ (n^(3*P.card-saving i))^m := Nat.pow_le_pow_left hb _
      _ ≤ _ := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) hm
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

end Erdos699.Peaks.Asym

namespace Erdos699

/-- The common-prime conjecture in columns 11, 13 and 16 through 25. -/
theorem asym_columns {n i j : ℕ} (hi : i = 11 ∨ i = 13 ∨ 16 ≤ i ∧ i ≤ 25) (hij : i < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases lt_or_ge n 8192 with hn | hn
  · exact AsymEarly.early (by omega) (by omega) hij hj hn
  · exact Peaks.Asym.comparison hi hn hij hj

end Erdos699
