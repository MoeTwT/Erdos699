module

public import Erdos699.EightWideLineFast
import Erdos699.EightWideLineBridge

/-!
# Soundness of the shorter crossing check

A marked crossing has a zero factor on each of the intersecting lines.
Discarding the final three graphs in either family is permitted because
every prefix of a compatible list is itself compatible.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset

set_option Elab.async false
set_option maxHeartbeats 1300000

private theorem value_zero (r : Row) {t : ℕ} (ht : t < 8) (hm : r.get t ≠ 0) :
    r.value (t:ℤ) = 0 := by
  rw [Row.value_eq,splitValue]
  exact Finset.prod_eq_zero (mem_range.mpr ht) (by rw [sub_self,zero_pow hm])

private theorem fastPair_eq (w : Grid) (dir : Bool) {i t : ℕ} (ht : t < 8) :
    fastPair (w.get t) (w.line dir i) dir i t ((w.line dir i).get t) =
      ((w.get t).value (height dir i t),(w.line dir i).value (t:ℤ)) := by
  unfold fastPair
  split
  · rfl
  next hn =>
    rw [value_zero _ ht hn]
    rw [Grid.line,Row.get_ofFun _ ht] at hn
    by_cases hi : i ≤ t
    · rw [ite_eq_left hi] at hn
      cases dir
      · exact Prod.ext (value_zero (w.get t) (hi.trans_lt ht) hn).symm rfl
      · rw [show height true i t = ((t-i:ℕ):ℤ) by simp [height,Nat.cast_sub hi]]
        exact Prod.ext (value_zero (w.get t) (t:=t-i) (by omega) hn).symm rfl
    exact False.elim (hn (ite_eq_right hi))

private theorem pushGraph_eq (w : Grid) (d : ℕ) (dir : Bool) {i : ℕ} (hi : i < 8)
    (tail : List (ℤ × ℤ)) : w.pushGraph d dir i tail = w.crossings d dir i ++ tail := by
  simp only [Grid.pushGraph,Grid.crossings,Grid.fastLine_eq w dir hi]
  split
  · have h3 := fastPair_eq w dir (i:=i) (t:=3) (by decide)
    have h4 := fastPair_eq w dir (i:=i) (t:=4) (by decide)
    have h6 := fastPair_eq w dir (i:=i) (t:=6) (by decide)
    have h7 := fastPair_eq w dir (i:=i) (t:=7) (by decide)
    simp only [Grid.get,Row.get] at h3 h4 h6 h7
    rw [h3,h4,h6,h7]
    rfl
  · rfl

private theorem compatible_prefix (p : ℤ × ℤ) (L R : List (ℤ × ℤ))
    (h : compatible p (L ++ R) = true) : compatible p L = true := by
  induction L generalizing p with
  | nil => rfl
  | cons q L ih =>
    rw [List.cons_append,compatible] at h
    rw [compatible]
    split at h
    next he =>
      rw [ite_eq_left he]
      exact ih _ h
    next he =>
      rw [ite_eq_right he,Bool.and_eq_true]
      rw [Bool.and_eq_true] at h
      exact ⟨h.1,ih _ h.2⟩

private theorem fastAligned_of_aligned {w : Grid} {d : ℕ} {dir : Bool}
    (h : w.aligned d dir = true) : w.fastAligned d dir = true := by
  unfold Grid.fastAligned
  rw [pushGraph_eq w d dir (i:=0) (by decide),pushGraph_eq w d dir (i:=1) (by decide),
    pushGraph_eq w d dir (i:=2) (by decide),pushGraph_eq w d dir (i:=3) (by decide),
    pushGraph_eq w d dir (i:=4) (by decide)]
  apply compatible_prefix _ _ (([5,6,7] : List ℕ).flatMap (w.crossings d dir))
  rw [Grid.aligned,show List.range 8 = [0,1,2,3,4,5,6,7] by decide] at h
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append,
    List.append_nil] using h

theorem fastPass_of_passes {d : ℕ} {w : Grid} (h : passes d w = true) :
    fastPass d w = true := by
  simp only [passes,Bool.and_eq_true] at h
  simp only [fastPass,Bool.and_eq_true]
  exact ⟨⟨fastAligned_of_aligned h.1.2,fastAligned_of_aligned h.2⟩,h.1.1⟩

end Erdos699.Peaks.Eight.Quint.Wide
