/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.NineEarly
public import Erdos699.NineBand1
public import Erdos699.NineBand2
public import Erdos699.PadeColumns

/-!
# A finite lower bound on any counterexample in columns 9 or 14

An interval of fourteen consecutive terms contains the complete
numerator at each index. The corresponding prime-power product has
two certified bounds whose exponents are 8/3 and 13/3, respectively.
-/

@[expose] public section
namespace Erdos699.Peaks.NineCRT
open E699Whole Finset

def cost (i : ℕ) := if i = 9 then 4 else 5

set_option exponentiation.threshold 1000000

theorem blocks {n i j d c : ℕ} {ps : List ℕ} (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers)
    (ha : 32768 ≤ n) (hb : n < 2^8192) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  rcases lt_or_ge n (2^285) with h | h
  · exact part1 hi ht (by omega) ha h
  exact part2 hi ht (by omega) h hb

theorem middle {n i : ℕ} (hi : i = 9 ∨ i = 14) (ha : 32768 ≤ n) (hb : n < 2^8192) :
    (1 * total n i)^3 ≤ n ^ (3*(indices i).card - cost i) := by
  rcases hi with rfl | rfl
  · exact blocks (j:=9) (d:=4) (c:=0) (ps:=[2,3,5,7]) le_rfl (by decide +kernel) ha hb
  · exact blocks (j:=14) (d:=5) (c:=0) (ps:=[2,3,5,7,11,13]) le_rfl (by decide +kernel) ha hb

set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem of_total_bound {n i j : ℕ} (hi : i = 9 ∨ i = 14) (hn : 32768 ≤ n)
    (hu : (1 * total n i)^3 ≤ n ^ (3*(indices i).card - cost i))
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
  let U : ℕ := 1 ^ m
  have hok : 3*A ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      (3*P.card - cost i)*m < D*3 ∧ 2*A = K*(K+1) := by
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨hD, hU, hm, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hle : L ≤ total n i := by
      apply prod_le_prod
      intro p hp
      exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    have hb : (1 * L)^3 ≤ n^(3*P.card-cost i) :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _).trans hu
    apply (Nat.pow_lt_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      _ = ((1 * L)^3)^m := by unfold U; rw [← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
      _ ≤ (n^(3*P.card-cost i))^m := Nat.pow_le_pow_left hb _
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
    have hl := log_peak (by omega : 14 ≤ n) hp (by omega : 1 ≤ i) (by omega)
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have hg' := PowerSieve.clipped_factorial_gain hij (by omega : 2*j ≤ n)
    (by unfold K; omega : K < i) (by unfold m K; omega : m + i ≤ 3*K+1) hA (peak n)
    (peak_le (by omega))
    (fun _ hp _ hd hc => carry_peak (by omega) (by omega : i ≤ 14) hp hd hc) f g hf
    (by intro q _ h; unfold f; rw [ite_eq_right h]; exact min_le_right _ _) hg hbad
  exact small_size (by omega : 8192 ≤ n) (by omega : 1 ≤ i) (by omega) hD hU hL hg'

set_option exponentiation.threshold 1000000 in
theorem middle_columns {n i j : ℕ} (hi : i = 9 ∨ i = 14) (hn : 32768 ≤ n)
    (hu : n < 2^8192)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  of_total_bound hi hn (middle hi hn hu) hij hj

end Erdos699.Peaks.NineCRT

namespace Erdos699

set_option exponentiation.threshold 1000000 in
/-- Columns 9 and 14 below the stated cutoff. -/
theorem nine_fourteen_initial {n i j : ℕ} (hi : i = 9 ∨ i = 14)
    (hij : i < j) (hj : j ≤ n / 2) (hn : n < 2^8192) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases lt_or_ge n 32768 with h | h
  · exact NineEarly.early (by omega) (by omega) hij hj h
  exact Peaks.NineCRT.middle_columns hi h hn hij hj

end Erdos699
