module

public import Erdos699.EightAdaptGlobal
public import Erdos699.EightAdaptBudget
public import Erdos699.EightAdaptSelect
public import Erdos699.EightFullQuint

/-! # At least seven different strong marks resist every pair of directions

Give full ordinary orders at precisely those strong marks already
known to resist all pairs. If the cost of doing so were small, the
selection theorem would produce another such mark outside the set.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

def selected (n j : ℕ) : Finset (ℕ × ℕ) :=
  (points n j).filter fun z => z.2 ≤ z.1 ∧ 0 < Focus.jet z.1 z.2 / 3 ∧ heavy n j z.1 z.2

theorem mem_selected {n j : ℕ} {z : ℕ × ℕ} :
    z ∈ selected n j ↔ (z.1 < 8 ∧ z.2 ∈ strongMarks n j z.1) ∧
      z.2 ≤ z.1 ∧ 0 < Focus.jet z.1 z.2 / 3 ∧ heavy n j z.1 z.2 := by
  rw [selected,mem_filter,mem_points]

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem charge_lower : 158099 ≤ ∑ z ∈ selected n j, charge z := by
  by_contra! hc
  have hn : 0 < n := by omega
  obtain ⟨t,s,ht,hs,hout,hc',hh⟩ := Adapt.select (S:=selected n j) (j:=j) hn
    (fun V hv => Adapt.loss_bound hij hj hbad hr (polynomial_of_charge hc V hv))
  exact hout (mem_selected.mpr ⟨⟨ht,strong hij hj ht hs hh⟩,hs,hc',hh⟩)

theorem seven : 7 ≤ (selected n j).card := by
  have h := (charge_lower hij hj hbad hr).trans
    (sum_le_sum (s:=selected n j) fun z _ => charge_le z)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
