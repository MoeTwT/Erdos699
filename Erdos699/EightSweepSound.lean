module

public import Erdos699.EightSweep
public import Erdos699.EightDoubleSound
import all Erdos699.EightMoreFastProof

/-! # Completeness of the occupied-row sweep and the free-row lookup -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem final_row {d : ℕ} {w : Grid}
    (h : sweep5 d w.r5.total (part5 w) = true)
    (ht : ∀ i, 5 < i → i < 8 → w.r5.get i = 0)
    (hp : passes d w = true) (hok : consistent d w = true) : False := by
  have hs := shape5 ht
  have he : w.r5.total = w.r5.a+w.r5.b+w.r5.c+w.r5.d+w.r5.e+w.r5.f :=
    congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.2 hp
  have ha : w.r5.a ≤ directCap d (part5 w) 5 0 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r5.b ≤ directCap d (part5 w) 5 1 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have hc' : w.r5.c ≤ directCap d (part5 w) 5 2 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 2 (by decide)
  have hd : w.r5.d ≤ directCap d (part5 w) 5 3 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 3 (by decide)
  have he' : w.r5.e ≤ directCap d (part5 w) 5 4 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 4 (by decide)
  have hf : w.r5.f ≤ directCap d (part5 w) 5 5 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 5 (by decide)
  unfold sweep5 at h
  dsimp only at h
  have h := skip_false h (by omega)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  have h := each_true h (le_min hd (by omega))
  have h := each_true h (le_min he' (by omega))
  rw [show w.r5.total-w.r5.a-w.r5.b-w.r5.c-w.r5.d-w.r5.e = w.r5.f by omega, hs] at h
  have heq : {part5 w with r5 := w.r5} = w := rfl
  simp [heq,hok,not_lt.mpr hf] at h

private theorem complete2 {d budget : ℕ} {w : Grid}
    (h : sweep2 d (w.r2.total+w.r5.total) budget (part2 w) = true) (hbgt : w.r2.total ≤ budget)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h2 : 1 ≤ w.r2.total)
    (hp : passes d w = true) (hok : consistent d w = true) : False := by
  have hs := shape2 (r:=w.r2) (ht 2 (by decide))
  have he : w.r2.total = w.r2.a+w.r2.b+w.r2.c := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.1 hp
  have ha : w.r2.a ≤ directCap d (part2 w) 2 0 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r2.b ≤ directCap d (part2 w) 2 1 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have hc' : w.r2.c ≤ directCap d (part2 w) 2 2 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 2 (by decide)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  dsimp only at h
  rw [show w.r2.total+w.r5.total-w.r2.a-w.r2.b-w.r2.c = w.r5.total by omega, hs, ← he] at h
  simp only [show w.r2.total ≠ 0 by omega, decide_false, Bool.false_or] at h
  exact final_row h (ht 5 (by decide)) hp hok

private theorem complete1 {d budget : ℕ} {w : Grid}
    (h : sweep1 d (w.r1.total+w.r2.total+w.r5.total) budget (part1 w) = true)
    (hbgt : w.r1.total+w.r2.total ≤ budget)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total)
    (h8 : d = 8 → 4 ≤ w.r0.total+w.r1.total)
    (hp : passes d w = true) (hok : consistent d w = true) : False := by
  have hs := shape1 (r:=w.r1) (ht 1 (by decide))
  have he : w.r1.total = w.r1.a+w.r1.b := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.1 hp
  have ha : w.r1.a ≤ directCap d (part1 w) 1 0 := by
    rw [direct1 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r1.b ≤ directCap d (part1 w) 1 1 := by
    rw [direct1 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  dsimp only at h
  rw [show w.r1.total+w.r2.total+w.r5.total-w.r1.a-w.r1.b = w.r2.total+w.r5.total by omega,
    hs, ← he] at h
  have h0 : (part1 w).r0.a = w.r0.total :=
    congrArg Row.total (shape0 (r:=w.r0) (ht 0 (by decide)))
  have h3 : ¬ (d = 8 ∧ (part1 w).r0.a+w.r1.a+w.r1.b < 4) := by omega
  simp only [show w.r1.total ≠ 0 by omega,h3,decide_false,Bool.false_or] at h
  exact complete2 h (by omega) ht h2 hp hok

theorem apply_sweepOccupied {d : ℕ} {w : Grid} (h : sweepOccupied d w.r3 w.r4 w.r6 w.r7 = true)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (hF : ∀ t ∈ ([3,4,6,7] : List ℕ), (w.get t).total = d)
    (hw : w.r0.total+w.r1.total+w.r2.total+w.r5.total = d+1)
    (h0 : 1 ≤ w.r0.total) (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (h7 : 7 ≤ d → 2 ≤ w.r0.total)
    (h8 : d = 8 → 4 ≤ w.r0.total+w.r1.total)
    (hp : passes d w = true) (hok : consistent d w = true) : False := by
  have hs := shape0 (r:=w.r0) (ht 0 (by decide))
  have he : w.r0.total = w.r0.a := congrArg Row.total hs.symm
  have ha : w.r0.a ≤ directCap d (part0 w) 0 0 := by
    rw [direct0]
    exact capacity_le (by decide) (partials w).1 hp 0 (by decide)
  have hbgt := budget_bound ht hw hF hp
  have hbase : (if 7 ≤ d then 2 else 1) ≤ w.r0.a := by split <;> omega
  have htail : 2 ≤ w.r1.total+w.r2.total := by omega
  unfold sweepOccupied at h
  dsimp only at h
  have hb : ¬ (min d (allowance d w.r3 w.r4 w.r6 w.r7) < (if 7 ≤ d then 2 else 1) + 2) := by omega
  have hd : ¬ (d = 8 ∧ min d (allowance d w.r3 w.r4 w.r6 w.r7) < 5) := by omega
  simp only [hb,hd,decide_false,Bool.false_or] at h
  have h := each_true h (le_min ha (by omega))
  rw [show d+1-w.r0.a = w.r1.total+w.r2.total+w.r5.total by omega,hs] at h
  have h := skip_false h (not_lt.mpr hbase)
  exact complete1 h (by omega) ht h1 h2 h8 hp hok

theorem apply_firstRow {d : ℕ} {A B C D : Row} {sixth seventh : ℕ → List Row}
    (hs : firstRow sixth seventh d A = true)
    (hb : allowedRow 4 d B) (hc : C ∈ sixth C.first) (hd : D ∈ seventh (rowKey D))
    (hlo : 14 ≤ A.count+B.count+C.count+D.count)
    (hm : C.first+2*A.first = 3*B.first ∧ D.first+3*A.first = 4*B.first ∧
      D.second+2*B.second = A.second+2*C.second)
    (hf : FreeBounds d A B C D) :
    sweepOccupied d A B C D = true := by
  obtain ⟨h2,h3,h4⟩ := free_fit_of_bounds hf
  have h := List.all_eq_true.mp hs B (mem_freeRows (by decide) hb)
  have h6 : 3*B.first-2*A.first = C.first := by omega
  simp only [pair,h2, Bool.not_true, Bool.false_or, h6] at h
  have h' := List.all_eq_true.mp h C hc
  have h7 : 512*(4*B.first-3*A.first) + (A.second+2*C.second-2*B.second) = rowKey D := by
    unfold rowKey
    omega
  simp only [third,h3,Bool.not_true,Bool.false_or,h7] at h'
  have h'' := List.all_eq_true.mp h' D hd
  simpa only [last,decide_eq_false (not_lt_of_ge hlo),h4,Bool.not_true,Bool.false_or] using h''

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
