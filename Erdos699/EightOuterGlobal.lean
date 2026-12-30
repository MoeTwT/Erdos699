module

public import Erdos699.EightOuterBox
public import Erdos699.EightOuterOrder
public import Erdos699.EightOuterPrice

/-! # A bound for the complementary region

Only the indicated cells may lose an order when the prescribed
directions fail. All large prime powers retain their column factors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset MvPolynomial Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem loss_bound (V : Field) (hv : Focus.allowed V) :
    n^124653 < Focus.loss n j V cost ^ 1000000 := by
  obtain ⟨G,hg,hd,hb,hG⟩ := outer_polynomial V hv
  have hval : 0 < valAt G n j :=
    Int.natAbs_pos.mpr (Geo.High.degree_twentyseven hij hj hbad hr hg hd hb)
  have heval : valAt G n j ≤ 2^3900 * n^27 :=
    grid_value hd hb (L:=52) (by rw [indices_card]; decide +kernel) (by omega) (by omega)
  have hf := Nat.mul_pos (Nat.mul_pos hval (Focus.loss_pos n j V cost)) (sides_pos hij hj)
  apply lt_of_not_ge
  intro hl
  apply outer_price hij hj hbad hr hf _ hl (order_bound hij hj hbad hG hf)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ heval) (sides_le hj)).trans
  rw [Nat.mul_right_comm (2^3900) (n^27),Nat.mul_assoc (2^3900 * Focus.loss n j V cost),← pow_add]

omit hbad in
theorem loss_exclusion (V : Field) (hv : Focus.allowed V) (hl : Focus.loss n j V cost ^ 1000000 ≤ n^124653) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (loss_bound hij hj hf hr V hv).not_ge hl

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
