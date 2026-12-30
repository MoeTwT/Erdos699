module

public import Mathlib

/-! # High digits of twice a multiple plus three

When the block size exceeds three, adding three leaves the next block
unchanged. Each unreduced weighted quotient is at least its weighted
residue, so two equal positive contributions already exceed one.
-/

@[expose] public section
namespace Erdos699.BlockSum
open Finset
set_option Elab.async false

theorem high_block {m q : ℕ} (hq : 3 < q) (hd : q ∣ m) :
    ((2*m+3) % q^2)/q = (2 * (m/q)) % q := by
  have hm : 2*m+3 = 3 + q*(2*(m/q)) := by
    rw [Nat.mul_left_comm q 2, Nat.mul_div_cancel' hd, Nat.add_comm]
  rw [pow_two, Nat.mod_mul_right_div_self, hm, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hq, zero_add]

theorem weighted_gt {S : Finset ℕ} {m D : ℕ} (q w : ℕ → ℕ)
    (hw : ∀ p ∈ S, w p * ((2 * (m / q p)) % q p) = D) (hD : 0 < D) (hs : 2 ≤ S.card) :
    D < ∑ p ∈ S, w p * (2 * (m / q p)) := by
  calc
    D < 2 * D := by omega
    _ ≤ S.card * D := Nat.mul_le_mul_right D hs
    _ = ∑ _p ∈ S, D := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun p hp => (hw p hp).ge.trans
      (Nat.mul_le_mul_left (w p) (Nat.mod_le _ _))

end Erdos699.BlockSum
