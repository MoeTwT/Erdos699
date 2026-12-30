module

public import Erdos699.Eight025ColumnLimits
public import Erdos699.EightHighTotal5102

/-! # Consequences of the higher weight bound for 5102 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Nine ShortSpan ShortSpan.Three Finset FlatThree.P87

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem joint_high5102 :
    n^171249728 * sharedWeight n j ^ 1000000 < (j*(n-j))^87000000 := by
  apply joint_of_weight (U:=185750001) hij hj hbad
    (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr)))
  · rw [hr]
    decide +kernel
  · rw [hr]
    exact Nat.lt_succ_of_le (PeakBoundary.high_total5102 hij hj hbad hr).2
  decide

theorem column_high5102 :
    n^968387 < j^1000000 ∧ sharedMass n j ^ 1000000 < n^83342 ∧
      sharedPower n j 7 ^ 1000000 < n^47419 := by
  have h := joint_high5102 hij hj hbad hr
  have h0 : 0 < n := by omega
  have ht : 87 * 968387 + 87000000 ≤ 171249728 := by decide
  have bound (u a b : ℕ) (ht' : 174000000 ≤ 171249728 + a * b)
      (hmw : u ^ a ≤ sharedWeight n j) : u^1000000 < n^b := by
    by_contra! hs
    apply h.not_ge
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : j ≤ n) (Nat.sub_le n j)) _).trans
    rw [mul_pow,← pow_add]
    apply (Nat.pow_le_pow_right h0 ht').trans
    rw [pow_add]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_left hmw 1000000)
    rw [Nat.mul_comm a b,pow_mul,← pow_mul u,Nat.mul_comm a,pow_mul]
    exact Nat.pow_le_pow_left hs _
  constructor
  · by_contra! hs
    have hw : 0 < sharedWeight n j := prod_pos fun _ hp =>
      pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _
    apply h.not_ge
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (le_of_eq (show j^87000000 = (j^1000000)^87
      by rw [← pow_mul]))).trans
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hs 87) (Nat.pow_le_pow_left (Nat.sub_le n j) _)).trans
    rw [← pow_mul,← pow_add,Nat.mul_comm 968387]
    exact (Nat.pow_le_pow_right h0 ht).trans (Nat.le_mul_of_pos_right _ (pow_pos hw _))
  constructor
  · exact bound _ 33 _ (by decide) (mass_to_weight (by rw [slot_pack hij hj hbad]; exact Or.inr (Or.inl hr)))
  apply bound _ 58 _ (by decide)
  have hslot : slot n 7 = 2 := congrArg Quad.d ((slot_pack hij hj hbad).trans hr)
  have h7 : 7 ∈ indices 8 := by decide +kernel
  have hd := dvd_prod_of_mem (fun p => sharedPower n j p ^ m (slot n p)) h7
  have hw : 0 < sharedWeight n j := prod_pos fun _ hp =>
    pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _
  rw [hslot, show m 2 = 58 by decide] at hd
  exact Nat.le_of_dvd hw hd

end Erdos699.Peaks.Eight.Residual
