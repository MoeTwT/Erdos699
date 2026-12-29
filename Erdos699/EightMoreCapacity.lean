module

public import Erdos699.EightWideLineGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Range

/-!
# Remaining capacity at a new grid point

When completing a partial grid, the new order must fit on both
intersecting graphs. Erasing whole rows never decreases this capacity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1400000

def blank : Row := ⟨0,0,0,0,0,0,0,0⟩

def capacity (d : ℕ) (v : Grid) (t i : ℕ) : ℕ :=
  d - max (v.line false i).total (v.line true (t-i)).total

def PartialAt (v w : Grid) (t : ℕ) : Prop :=
  v.get t = blank ∧ ∀ j < 8, v.get j = blank ∨ v.get j = w.get j

private theorem sum_row (r : Row) : r.total = ∑ j ∈ Finset.range 8, r.get j := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Row.get,Row.total]

private theorem get_blank (i : ℕ) : blank.get i = 0 := by
  unfold Row.get
  split <;> rfl

private theorem line_incr {v w : Grid} {t i : ℕ} {b : Bool}
    (ht : t < 8) (hi : i ≤ t) (hv : PartialAt v w t) :
    (v.line b i).total + (w.get t).get (if b then t-i else i) ≤ (w.line b i).total := by
  have eq (g : Grid) (j : ℕ) (hj : j < 8) :
      (g.line b i).get j = if i ≤ j then (g.get j).get (if b then j-i else i) else 0 :=
    Row.get_ofFun _ hj
  have hm := Finset.mem_range.mpr ht
  rw [sum_row,sum_row,← Finset.sum_erase_add _ _ hm,← Finset.sum_erase_add _ (w.line b i).get hm,
    eq v t ht,eq w t ht,ite_eq_left hi,ite_eq_left hi,hv.1,get_blank,add_zero]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro j hj
  have h := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
  rw [eq v j h,eq w j h]
  rcases hv.2 j h with he|he
  · rw [he,get_blank,ite_self]
    exact Nat.zero_le _
  rw [he]

theorem capacity_le {v w : Grid} {d t : ℕ} (ht : t < 8) (hv : PartialAt v w t)
    (hp : passes d w = true) (i : ℕ) (hi : i ≤ t) : (w.get t).get i ≤ capacity d v t i := by
  have hfit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1
  have h (j : ℕ) (hj : j ≤ t) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hfit j (List.mem_range.mpr (hj.trans_lt ht)))
  have h1 := (line_incr (b:=false) ht hi hv).trans (of_decide_eq_true (h i hi).1)
  have h2 := (line_incr (b:=true) ht (Nat.sub_le t i) hv).trans
    (of_decide_eq_true (h (t-i) (Nat.sub_le t i)).2)
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.sub_sub_self hi] at h1 h2
  unfold capacity
  omega

def each (m : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (m+1)).all f

theorem each_true {m : ℕ} {f : ℕ → Bool} (h : each m f = true) {i : ℕ} (hi : i ≤ m) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem skip_false {p : Prop} [Decidable p] {b : Bool}
    (h : (decide p || b) = true) (hp : ¬p) : b = true :=
  (Bool.or_eq_true_iff.mp h).resolve_left (fun x => hp (of_decide_eq_true x))

end Erdos699.Peaks.Eight.Quint.Wide
