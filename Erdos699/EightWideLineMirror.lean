module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightWideLineBridge
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Reflection preserves the crossing test

Reflecting all labels s to t−s swaps the two graph families. Every
vertical value is multiplied by the same sign, because all four free
orders equal the degree. This sign cancels in the crossing comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem short_value (r : Row) {t : ℕ} (ht : t < 8)
    (hs : ∀ i, t < i → i < 8 → r.get i = 0) (z : ℤ) :
    r.value z = ∏ i ∈ range (t+1), (z-i)^(r.get i) := by
  rw [Row.value_eq,splitValue]
  apply Eq.symm
  apply Finset.prod_subset (range_mono (show t+1 ≤ 8 by omega))
  intro i hi hn
  rw [hs i (by simpa using hn) (mem_range.mp hi),pow_zero]

theorem Row.value_rev (r : Row) {t d : ℕ} (ht : t < 8)
    (hs : ∀ i, t < i → i < 8 → r.get i = 0) (hd : r.total = d) (z : ℤ) :
    (r.rev t).value ((t:ℤ)-z) = (-1:ℤ)^d * r.value z := by
  have hp : ∀ i, t < i → i < 8 → (r.rev t).get i = 0 := by
    intro i hi hi8
    rw [Row.get_rev r hi8,ite_eq_right hi.not_ge]
  have hsum : (∑ i ∈ range (t+1), r.get i) = d := by
    rw [← hd,Row.total_eq]
    apply Finset.sum_subset (range_mono (show t+1 ≤ 8 by omega))
    intro i hi hn
    exact hs i (by simpa using hn) (mem_range.mp hi)
  rw [short_value _ ht hp,short_value r ht hs,← hsum,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  rw [← Finset.prod_range_reflect (fun i => (-1:ℤ)^(r.get i)*(z-i)^(r.get i)) (t+1)]
  apply prod_congr rfl
  intro i hi
  have hit : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Row.get_rev r (hit.trans_lt ht),ite_eq_left hit,Nat.cast_sub hit,
    ← mul_pow]
  congr 1
  ring

theorem Grid.line_mirror (w : Grid) (dir : Bool) {i : ℕ} (hi : i < 8) :
    w.mirror.line dir i = w.line (!dir) i := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  cases dir <;> rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private def flipPair (d : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((-1:ℤ)^d*p.1,p.2)

private theorem compatible_flip (d : ℕ) (p : ℤ × ℤ) (L : List (ℤ × ℤ))
    (h : compatible p L = true) : compatible (flipPair d p) (L.map (flipPair d)) = true := by
  induction L generalizing p with
  | nil => rfl
  | cons q L ih =>
    rw [compatible] at h
    rw [List.map_cons,compatible]
    have he : (flipPair d p).1 = 0 ↔ p.1 = 0 := by
      rw [flipPair,mul_eq_zero]
      simp [pow_ne_zero d (by decide : (-1:ℤ) ≠ 0)]
    by_cases hz : p.1 = 0
    · rw [ite_eq_left hz] at h
      rw [ite_eq_left (he.mpr hz)]
      exact ih q h
    rw [ite_eq_right hz,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ite_eq_right (mt he.mp hz),Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,ih p h.2⟩
    simp only [flipPair,mul_assoc,h.1]
    ring

private theorem mirror_crossings {w : Grid} {d : ℕ}
    (hshape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0) (hfull : w.Full d)
    (dir : Bool) {i : ℕ} (hi : i < 8) :
    w.mirror.crossings d dir i = (w.crossings d (!dir) i).map (flipPair d) := by
  simp only [Grid.crossings,w.line_mirror dir hi]
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht8 : t < 8 := by simp at ht; omega
    have he : height dir i t = (t:ℤ) - height (!dir) i t := by
      cases dir <;> simp [height]
    simp only [Function.comp_apply,flipPair,w.get_mirror ht8,he,
      Row.value_rev _ ht8 (hshape t ht8) (hfull t ht)]
  · rfl

private theorem mirror_aligned {w : Grid} {d : ℕ}
    (hshape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0) (hfull : w.Full d)
    (dir : Bool) (h : w.aligned d (!dir) = true) : w.mirror.aligned d dir = true := by
  have hh := compatible_flip d (0,0) _ h
  have he : flipPair d (0,0) = (0,0) := by simp [flipPair]
  rw [he,List.map_flatMap] at hh
  unfold Grid.aligned
  have heq (L : List ℕ) (hl : ∀ i ∈ L, i < 8) :
      L.flatMap (w.mirror.crossings d dir) =
        L.flatMap (fun i => (w.crossings d (!dir) i).map (flipPair d)) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons,List.flatMap_cons,mirror_crossings hshape hfull dir
        (hl i List.mem_cons_self),ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
  rw [heq (List.range 8) (fun _ hi => List.mem_range.mp hi)]
  exact hh

theorem Grid.mirror_passes {w : Grid} {d : ℕ} (h : passes d w = true)
    (hshape : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0) (hfull : w.Full d) :
    passes d w.mirror = true := by
  simp only [passes,Bool.and_eq_true,Grid.fits_iff] at h ⊢
  refine ⟨⟨?_,mirror_aligned hshape hfull false h.2⟩,mirror_aligned hshape hfull true h.1.2⟩
  intro dir i hi
  rw [w.line_mirror dir hi]
  exact h.1.1 _ i hi

end Erdos699.Peaks.Eight.Quint.Wide
