module

public import Erdos699.EightAdaptDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Interpolation after restoring full vanishing at selected cells

The starting system uses 354 equations with 41997 extra bits. The
increase at a cell depends only on its own layers. Any six cells fit,
and the sum of the increases can also certify larger sets.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

def bill (L : List Row) : ℕ :=
  L.length * 3848 + (L.map (fun R => Focus.wideBits R + 9)).sum

private theorem bill_append (L M : List Row) : bill (L ++ M) = bill L + bill M := by
  simp only [bill,List.length_append,List.map_append,List.sum_append,Nat.add_mul]
  omega

private theorem bill_range (m : ℕ) (f : ℕ → List Row) :
    bill ((List.range m).flatMap f) = ∑ i ∈ range m, bill (f i) := by
  induction m with
  | zero => simp [bill]
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,bill_append,ih,sum_range_succ]
    simp

def cellPrice (b : ℕ → ℕ → ℕ) (t s : ℕ) : ℕ :=
  bill ((List.range (Focus.jet t s)).flatMap fun k =>
    (Outer.layer Focus.jet b t s k).map fun w => (t,s,k,w))

private theorem bill_sum (b : ℕ → ℕ → ℕ) :
    bill (Outer.equationList Focus.jet b) =
      ∑ t ∈ range 8, ∑ s ∈ range (t+1), cellPrice b t s := by
  simp only [Outer.equationList,cellPrice,bill_range]

private theorem cell_congr {b c : ℕ → ℕ → ℕ} {t s : ℕ} (h : b t s = c t s) :
    cellPrice b t s = cellPrice c t s := by
  simp only [cellPrice,Outer.layer,h]

def charge (p : ℕ × ℕ) : ℕ :=
  if p.1 < 8 ∧ p.2 ≤ p.1 then
    cellPrice (fun _ _ => 0) p.1 p.2 - cellPrice (cost ∅) p.1 p.2
  else 0

theorem charge_le (p : ℕ × ℕ) : charge p ≤ 26201 := by
  have table : ∀ t ∈ range 8, ∀ s ∈ range (t+1), charge (t,s) ≤ 26201 := by
    decide +kernel
  by_cases h : p.1 < 8 ∧ p.2 ≤ p.1
  · exact table p.1 (mem_range.mpr h.1) p.2 (mem_range.mpr (Nat.lt_succ_of_le h.2))
  rw [charge,ite_eq_right h]
  exact Nat.zero_le _

private theorem baseline : bill (Outer.equationList Focus.jet (cost ∅)) = 1404189 := by
  decide +kernel

private theorem cell_bound (S : Finset (ℕ × ℕ)) {t s : ℕ} (ht : t < 8) (hs : s ≤ t) :
    cellPrice (cost S) t s ≤ cellPrice (cost ∅) t s +
      (if (t,s) ∈ S then charge (t,s) else 0) := by
  by_cases hm : (t,s) ∈ S
  · have h : cost S t s = 0 := ite_eq_left hm
    rw [cell_congr (c:=fun _ _ => 0) h,ite_eq_left hm,charge]
    dsimp only
    rw [ite_eq_left (And.intro ht hs)]
    omega
  rw [ite_eq_right hm,Nat.add_zero]
  exact (cell_congr (b:=cost S) (c:=cost ∅) (t:=t) (s:=s) (by simp [cost,hm])).le

private theorem charge_sum (S : Finset (ℕ × ℕ)) :
    (∑ t ∈ range 8, ∑ s ∈ range (t+1), if (t,s) ∈ S then charge (t,s) else 0) ≤
      ∑ p ∈ S, charge p := by
  calc
    _ ≤ ∑ t ∈ range 8, ∑ s ∈ range 8, if (t,s) ∈ S then charge (t,s) else 0 := by
      refine sum_le_sum fun t ht => sum_le_sum_of_subset (range_mono ?_)
      exact mem_range.mp ht
    _ = ∑ p ∈ ((range 8) ×ˢ (range 8)).filter (· ∈ S), charge p := by
      rw [sum_filter,sum_product]
    _ ≤ ∑ p ∈ S, charge p := sum_le_sum_of_subset fun _ hp => (mem_filter.mp hp).2

theorem polynomial_of_charge {S : Finset (ℕ × ℕ)} (hs : (∑ p ∈ S, charge p) < 158099)
    (V : Field) (hv : Focus.allowed V) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      Focus.fits G V Focus.jet (cost S) := by
  apply Outer.polynomial_of_budget Focus.jet (cost S) V hv
  have h : bill (Outer.equationList Focus.jet (cost S)) ≤
      bill (Outer.equationList Focus.jet (cost ∅)) +
      (∑ t ∈ range 8, ∑ s ∈ range (t+1), if (t,s) ∈ S then charge (t,s) else 0) := by
    rw [bill_sum,bill_sum]
    simp only [← sum_add_distrib]
    exact sum_le_sum fun _ ht => sum_le_sum fun _ hs' =>
      cell_bound S (mem_range.mp ht) (Nat.le_of_lt_succ (mem_range.mp hs'))
  rw [baseline] at h
  exact h.trans_lt (Nat.add_lt_add_left ((charge_sum S).trans_lt hs) 1404189)

theorem polynomial {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 6) (V : Field) (hv : Focus.allowed V) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      Focus.fits G V Focus.jet (cost S) := by
  apply polynomial_of_charge _ V hv
  calc
    (∑ p ∈ S, charge p) ≤ ∑ _p ∈ S, 26201 := sum_le_sum fun p _ => charge_le p
    _ = S.card * 26201 := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ 6 * 26201 := Nat.mul_le_mul_right _ hs
    _ < 158099 := by decide

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
