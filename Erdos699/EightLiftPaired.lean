module

public import Erdos699.EightLiftMirror
import all Erdos699.EightExactRowProduct

/-! # The paired lower bound for missing levels

The largest one-sided weight is six. On reflection the two weights
sum to at most eleven, even at an off-center cell of maximum weight.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1100000000

def otherNeed (t s : ℕ) := bonus right left mirror t s

def otherLoss (n j : ℕ) := deficit n j right left mirror

theorem pair_weights :
    ∀ t ∈ range 8, ∀ s ∈ range (t+1),
      need t s + otherNeed t s ≤ 11 ∧ (need t s = 0 → otherNeed t s = 0) := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad

theorem otherLoss_eq :
    otherLoss n j = ∏ p ∈ support n j,
      (p ^ remainderOrder n j p) ^ otherNeed (slot n p) (j % top n 8 p) := by
  rw [support,prod_filter,otherLoss,deficit]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hc,h8⟩ := mem_filter.mp hp
  obtain ⟨hprime,hd,hz⟩ := Nat.mem_primeFactors.mp hc
  have he : 0 < depth n 8 p :=
    ((hprime.dvd_iff_one_le_factorization hz).mp hd).trans (short_valuation (by omega) hprime)
  have hs := (label_of_top hij hj hbad hprime h8 (slot_lt n p) (slot_dvd n p) he).2.1
  have h : deficitFactor n j right left mirror p =
      (p ^ remainderOrder n j p) ^ otherNeed (slot n p) (j % top n 8 p) := by
    unfold deficitFactor remainderOrder
    dsimp only
    by_cases hw : need (slot n p) (j % top n 8 p) = 0
    · have he' := (pair_weights _ (mem_range.mpr (slot_lt n p))
        _ (mem_range.mpr (Nat.lt_succ_of_le hs))).2 hw
      rw [he',pow_zero]
      unfold shortfall
      unfold otherNeed at he'
      rw [he',pow_zero]
    rw [reach,ite_eq_right hw]
    rfl
  rw [h]
  split
  · rfl
  rename_i h0
  rw [Nat.eq_zero_of_not_pos h0,pow_zero,one_pow]

theorem paired_loss : loss n j * otherLoss n j ≤ mass n j ^ 11 := by
  rw [loss_eq,otherLoss_eq hij hj hbad,← prod_mul_distrib,mass,← prod_pow]
  apply prod_le_prod
  intro p hp
  obtain ⟨hprime,_,_,hs,_⟩ := support_cell hij hj hbad hp
  rw [← pow_add]
  exact Nat.pow_le_pow_right (pow_pos hprime.pos _) (pair_weights _ (mem_range.mpr (slot_lt n p))
    _ (mem_range.mpr (Nat.lt_succ_of_le hs))).1

include hr

theorem other_lower : n^247921 < otherLoss n j ^ 1000000 := by
  have hn := CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))
  obtain ⟨G,hpos,hb,hg⟩ := reflected_witness hij hj hn
  have hf := Nat.mul_pos (Nat.mul_pos (frame_pos hij hj hbad right left mirror)
    (deficit_pos n j right left mirror)) hpos
  have hp := funded_paid hij hj hbad (deficit_funded hij hj hbad right left mirror)
  have hv := weighted_prime_bound hij hj hbad reflected_triangle hg hp hf
  have hu : frame n j right left mirror * otherLoss n j * G ≤
      2^2000013 * n^241 * otherLoss n j := by
    rw [Nat.mul_comm _ G, show 241 = 76+165 by decide, pow_add n 76,
      ← Nat.mul_assoc (2^2000013), Nat.mul_assoc (2^2000013 * n^76)]
    exact Nat.mul_le_mul hb (Nat.mul_le_mul_right _ (reflected_stock hij hj))
  exact lt_of_not_ge fun h => sharp_obstruction_with (m:=row) (D:=241) (M:=427)
    hij hj hbad hr (by decide +kernel) (by decide) (by decide) (by decide +kernel) hf hu h hv

theorem paired_mass : n^495842 < mass n j ^ 11000000 := by
  have h1 := loss_lower hij hj hbad hr
  have h2 := other_lower hij hj hbad hr
  have hh := (Nat.mul_lt_mul_of_pos_right h1
    (pow_pos (by clear * - hij hj; omega : 0 < n) 247921)).trans_le
      (Nat.mul_le_mul_left _ h2.le)
  rw [← pow_add,← mul_pow] at hh
  rw [show 11000000 = 11*1000000 by decide, pow_mul]
  exact hh.trans_le (Nat.pow_le_pow_left (paired_loss hij hj hbad) _)

omit hbad in
theorem paired_exclusion (hm : mass n j ^ 11000000 ≤ n^495842) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (paired_mass hij hj hf hr).not_ge hm

end Erdos699.Peaks.Eight.LiftDigit.Joint76
