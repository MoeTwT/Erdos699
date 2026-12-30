module

public import Erdos699.EightLiftRows
public import Erdos699.EightLiftArrears
public import Erdos699.EightLiftSharp

/-! # A lower bound for the total missing order in every layout of 5102

No set of occupied cells is prescribed. The first inequality retains the
actual value of the weighted product, including all five central lines.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 1100000000

variable {n j Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem stock_lower (hz : 0 < Z) (hpay : paid n j Z left right slope) :
    n^165247921 < (stock n j * Z)^1000000 := by
  obtain ⟨F,hf,hb,hv⟩ := comparison hij hj hbad hr hz hpay
  exact lt_of_not_ge (fun h => sharp_obstruction_extra (m:=row) (D:=76) (M:=427) (K:=165)
    hij hj hbad hr (by decide +kernel) (by decide) (by decide) (by decide +kernel) hf hb h hv)

theorem supplement_lower (hz : 0 < Z) (hpay : paid n j Z left right slope) :
    n^247921 < Z^1000000 := by
  have h := (stock_lower hij hj hbad hr hz hpay).trans_le
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right Z (stock_bound hij hj)) _)
  rw [show 165247921 = 165*1000000+247921 by decide, pow_add, pow_mul, mul_pow] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem exact_lower : n^247921 < arrears n j left right slope ^ 1000000 :=
  supplement_lower hij hj hbad hr (arrears_pos n j left right slope)
    (arrears_paid hij hj hbad left right slope)

theorem loss_lower : n^247921 < loss n j ^ 1000000 :=
  supplement_lower hij hj hbad hr (deficit_pos n j left right slope)
    (funded_paid hij hj hbad (deficit_funded hij hj hbad left right slope))

theorem row_lower : n^247921 < rowLoss n ^ 1000000 :=
  (loss_lower hij hj hbad hr).trans_le
    (Nat.pow_le_pow_left (Nat.le_of_dvd (rowLoss_pos n) (loss_dvd_rowLoss hij hj hbad)) _)

omit hbad in
theorem exact_exclusion
    (h : (stock n j * arrears n j left right slope)^1000000 ≤ n^165247921) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  exact (stock_lower hij hj hf hr (arrears_pos n j left right slope)
    (arrears_paid hij hj hf left right slope)).not_ge h

omit hbad in
theorem row_exclusion (h : rowLoss n ^ 1000000 ≤ n^247921) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (row_lower hij hj hf hr).not_ge h

end Erdos699.Peaks.Eight.LiftDigit.Joint76
