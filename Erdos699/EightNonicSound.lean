module

public import Erdos699.EightNonicData
public import Erdos699.EightNonicOccupied
import Mathlib.Tactic.ClearExcept

/-!
# Soundness of the nonic scan

A total order of 47 would allow no simple point. At most four distinct
points would then lie on each free row, and at most five outside them.
Thus the total is 46, with at most two simple points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide Finset

set_option Elab.async false
set_option maxHeartbeats 550000

private theorem losses {w : Grid} (h : Conditions w) :
    w.r0.total+w.r1.total+w.r2.total+w.r5.total = 10 ∧
    singles w ≤ 2 ∧ loss w.r3+loss w.r4+loss w.r6+loss w.r7 ≤ 1 := by
  have hc := h.counts
  have ho := h.occupied
  have hd := h.defect
  have ha : w.r3.total = 9 := h.full 3 (by decide)
  have hb : w.r4.total = 9 := h.full 4 (by decide)
  have he : w.r6.total = 9 := h.full 6 (by decide)
  have hf : w.r7.total = 9 := h.full 7 (by decide)
  have h0 := count_le w.r0
  have h1 := count_le w.r1
  have h2 := count_le w.r2
  have h3 := count_le w.r3
  have h4 := count_le w.r4
  have h5 := count_le w.r5
  have h6 := count_le w.r6
  have h7 := count_le w.r7
  unfold support at hc
  unfold singles at hd
  have l3 : w.r3.count ≤ 4+w.r3.singles := by clear * - h3 ha; omega
  have l4 : w.r4.count ≤ 4+w.r4.singles := by clear * - h4 hb; omega
  have l6 : w.r6.count ≤ 4+w.r6.singles := by clear * - h6 he; omega
  have l7 : w.r7.count ≤ 4+w.r7.singles := by clear * - h7 hf; omega
  have hbnd : 2*(w.r0.count+w.r1.count+w.r2.count+w.r5.count) ≤
      w.r0.total+w.r1.total+w.r2.total+w.r5.total+
        (w.r0.singles+w.r1.singles+w.r2.singles+w.r5.singles) := by
    clear * - h0 h1 h2 h5
    omega
  clear * - l3 l4 l6 l7 hc ho hd hbnd
  have hx : w.r0.total+w.r1.total+w.r2.total+w.r5.total = 10 := by omega
  refine ⟨hx,by unfold singles;omega,?_⟩
  have e3 := Nat.sub_add_cancel l3
  have e4 := Nat.sub_add_cancel l4
  have e6 := Nat.sub_add_cancel l6
  have e7 := Nat.sub_add_cancel l7
  unfold loss
  omega

private theorem mem_getRows {f : ℕ → List Row} {r : Row} {k left : ℕ}
    (h : r ∈ f (100000*loss r + k)) (hl : loss r ≤ left) (hu : loss r ≤ 1) :
    r ∈ getRows f left k := by
  by_cases hz : left = 0
  · rw [getRows,ite_eq_left hz]
    simpa [show loss r = 0 by omega] using h
  rw [getRows,ite_eq_right hz,List.mem_append]
  rcases (show loss r = 0 ∨ loss r = 1 by omega) with he|he
  · exact Or.inl (by simpa [he] using h)
  · exact Or.inr (by simpa [he] using h)

variable {six seven : ℕ → List Row}
    (hSix : ∀ {r : Row}, Valid 6 r → r ∈ six (100000 * loss r + r.first))
    (hSeven : ∀ {r : Row}, Valid 7 r → r ∈ seven (100000 * loss r + rowKey r))
include hSix hSeven

private theorem test {A B C D : Row} (hs : (rowList 3).all (checkA six seven) = true)
    (ha : Valid 3 A) (hb : Valid 4 B) (hc : Valid 6 C) (hd : Valid 7 D)
    (hl : loss A+loss B+loss C+loss D ≤ 1)
    (hsi : A.singles+B.singles+C.singles+D.singles ≤ 2)
    (hm : C.first+2*A.first = 3*B.first ∧ D.first+3*A.first = 4*B.first ∧
      D.second+2*B.second = A.second+2*C.second)
    (hf : FreeBounds 9 A B C D) : completeOccupied 9 A B C D = true := by
  obtain ⟨h2,h3,h4⟩ := free_fit_of_bounds hf
  have h := List.all_eq_true.mp hs A (mem_list (by decide) ha)
  rw [checkA] at h
  have h' := List.all_eq_true.mp h B (mem_list (by decide) hb)
  have h6 : 3*B.first-2*A.first = C.first := by clear * - hm; omega
  have ha' : ¬ 1 < loss A + loss B := by clear * - hl; omega
  have hb' : ¬ 2 < A.singles+B.singles := by clear * - hsi; omega
  simp only [checkB,ha',hb',decide_false,h2,Bool.not_true,Bool.false_or,h6] at h'
  have h'' := List.all_eq_true.mp h' C (mem_getRows (hSix hc) (by clear * - hl; omega) hc.2.2.2)
  have h7 : 512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second) = rowKey D := by
    clear * - hm
    unfold rowKey
    omega
  have hc' : ¬ 2 < A.singles+B.singles+C.singles := by clear * - hsi; omega
  simp only [checkC,hc',decide_false,h3,Bool.not_true,Bool.false_or,h7] at h''
  have ht := List.all_eq_true.mp h'' D (mem_getRows (hSeven hd) (by clear * - hl; omega) hd.2.2.2)
  simpa only [checkLast,not_lt.mpr hsi,decide_false,h4,Bool.not_true,Bool.false_or] using ht

theorem reject {w : Grid} (hs : (rowList 3).all (checkA six seven) = true)
    (h : Conditions w) : False := by
  obtain ⟨ho,hi,hl⟩ := losses h
  have hsi := hi
  unfold singles at hsi
  have ha : Valid 3 w.r3 :=
    ⟨h.full 3 (by decide),h.shape 3 (by decide),by clear * - hsi; omega,by clear * - hl; omega⟩
  have hb : Valid 4 w.r4 :=
    ⟨h.full 4 (by decide),h.shape 4 (by decide),by clear * - hsi; omega,by clear * - hl; omega⟩
  have hc : Valid 6 w.r6 :=
    ⟨h.full 6 (by decide),h.shape 6 (by decide),by clear * - hsi; omega,by clear * - hl; omega⟩
  have hd : Valid 7 w.r7 :=
    ⟨h.full 7 (by decide),h.shape 7 (by decide),by clear * - hsi; omega,by clear * - hl; omega⟩
  have h0 : w.r0.total = w.r0.a := by
    have hz : ∀ i, 0 < i → i < 8 → w.r0.get i = 0 := h.shape 0 (by decide)
    rw [Row.total_eq]
    exact (sum_eq_single_of_mem 0 (by decide) fun i hm hn =>
      hz i (Nat.pos_of_ne_zero hn) (mem_range.mp hm)).trans rfl
  have hfit : FreeBounds 9 w.r3 w.r4 w.r6 w.r7 :=
    Grid.free_bounds h.pass (reserve 9) (h.origin.trans_eq h0)
  have ht := test hSix hSeven hs ha hb hc hd hl (by clear * - hsi; omega) h.moments hfit
  exact apply_completeOccupied (w:=w) ht h.shape h.full ho (h.pos 1 (by decide))
    (h.pos 2 (by decide)) (h.pos 5 (by decide)) h.origin rfl h.counts hi h.pass

end Erdos699.Peaks.Eight.Quint.Nonic
