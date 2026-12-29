module

public import Erdos699.EightVariableProduct
public import Erdos699.EightExtendedSections
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pooling the dimensions of the local multiplier spaces

For a fixed upper bound on the total order along a row, the sum of
the available triangular dimensions is least when the orders are
as equal as possible. The supporting line through adjacent integers
gives the bound without any divisibility condition on that total.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000

private theorem tangent {k a m : ℕ} (ha : a ≤ k) (hm : m ≤ k) :
    Multi.triangle (k-a) + (k+1-a)*a ≤ Multi.triangle (k-m) + (k+1-a)*m := by
  unfold Multi.triangle
  have hone (u : ℕ) : u ≤ u*u := by
    cases u with
    | zero => simp
    | succ u => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h : (k-a+1)*(k-a+2) + 2*((k+1-a)*a) ≤
      (k-m+1)*(k-m+2) + 2*((k+1-a)*m) := by
    rcases le_total a m with h|h
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show a+s+r-a = s+r by omega,show a+s+r-(a+s) = r by omega,
        show a+s+r+1-a = s+r+1 by omega]
      nlinarith only [hone s]
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [show m+s+r-(m+s) = r by omega,show m+s+r-m = s+r by omega,
        show m+s+r+1-(m+s) = r+1 by omega]
      nlinarith only [Nat.zero_le (s*s),Nat.zero_le s]
  omega

def columns (k q S : ℕ) :=
  let a := S/q
  q*(Multi.triangle (k-a)+(k+1-a)*a) - (k+1-a)*S

theorem columns_le {k S : ℕ} {P : Finset GridPt} {μ : GridPt → ℕ}
    (hk : S ≤ k) (ht : ∑ p ∈ P, μ p ≤ S) :
    columns k P.card S ≤ ∑ p ∈ P, Multi.triangle (k-μ p) := by
  have h := sum_le_sum (s:=P) fun p hp =>
    tangent (a:=S/P.card) ((Nat.div_le_self _ _).trans hk)
      ((single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hp).trans (ht.trans hk))
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at h
  exact Nat.sub_le_iff_le_add.mpr (h.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ht)))

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
