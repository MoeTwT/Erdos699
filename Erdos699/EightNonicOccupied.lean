module

public import Erdos699.EightNonicScan
import all Erdos699.EightMoreFastProof

/-! # The occupied capacity test covers every admissible completion -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

theorem count_le (r : Row) : 2*r.count ≤ r.total+r.singles := by
  have h (a : ℕ) : 2*(if a = 0 then 0 else 1) ≤ a+(if a = 1 then 1 else 0) := by
    split_ifs <;> omega
  have ha := h r.a
  have hb := h r.b
  have hc := h r.c
  have hd := h r.d
  have he := h r.e
  have hf := h r.f
  have hg := h r.g
  have hh := h r.h
  unfold Row.count Row.total Row.singles
  omega

private theorem final_row {d m : ℕ} {w : Grid}
    (h : complete5 d w.r5.total m (part5 w) = true)
    (ht : ∀ i, 5 < i → i < 8 → w.r5.get i = 0)
    (hc : m+w.r5.count = 22) (hsi : singles w ≤ 2) (hp : passes d w = true) : False := by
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
  unfold complete5 at h
  dsimp only at h
  have h := skip_false h (by omega)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  have h := each_true h (le_min hd (by omega))
  have h := each_true h (le_min he' (by omega))
  rw [show w.r5.total-w.r5.a-w.r5.b-w.r5.c-w.r5.d-w.r5.e = w.r5.f by omega, hs] at h
  have heq : {part5 w with r5 := w.r5} = w := rfl
  have hs' : quickReject d w = false := by
    simp only [passes,Bool.and_eq_true] at hp
    simp [quickReject,hp.1.1,hp.1.2,hp.2]
  simp only [heq, hs', hc, not_lt.mpr hsi,not_lt.mpr hf,ne_eq,not_true_eq_false,decide_false,
    Bool.false_or] at h
  contradiction

private theorem done2 {d m budget : ℕ} {w : Grid}
    (h : complete2 d (w.r2.total+w.r5.total) m budget (part2 w) = true) (hbgt : w.r2.total ≤ budget)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (hc : m+w.r2.count+w.r5.count = 22) (hsi : singles w ≤ 2) (hp : passes d w = true) : False := by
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
  have hn := positive_count h5
  have h1 : ¬ 2 < singles {part2 w with r2 := w.r2} := by
    simp only [singles,part2,part1,part0,show blank.singles = 0 by rfl]
    unfold singles at hsi
    omega
  have h3 : ¬ 22 < m+w.r2.count+1 := by omega
  simp only [show w.r2.total ≠ 0 by omega, h1, h3, decide_false, Bool.false_or] at h
  exact final_row h (ht 5 (by decide)) hc hsi hp

private theorem done1 {d m budget : ℕ} {w : Grid}
    (h : complete1 d (w.r1.total+w.r2.total+w.r5.total) m budget (part1 w) = true)
    (hbgt : w.r1.total+w.r2.total ≤ budget)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (hc : m+w.r1.count+w.r2.count+w.r5.count = 22) (hsi : singles w ≤ 2) (hp : passes d w = true) : False := by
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
  have hn2 := positive_count h2
  have hn5 := positive_count h5
  have h3 : ¬ 22 < m+w.r1.count+2 := by omega
  have hu : ¬ 2 < singles {part1 w with r1 := w.r1} := by
    simp only [singles,part1,part0,show blank.singles = 0 by rfl]
    unfold singles at hsi
    omega
  simp only [show w.r1.total ≠ 0 by omega, hu, h3, decide_false, Bool.false_or] at h
  exact done2 h (by omega) ht h2 h5 hc hsi hp

theorem apply_completeOccupied {d : ℕ} {w : Grid} (h : completeOccupied d w.r3 w.r4 w.r6 w.r7 = true)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (hF : ∀ t ∈ ([3,4,6,7] : List ℕ), (w.get t).total = d)
    (hw : w.r0.total+w.r1.total+w.r2.total+w.r5.total = d+1)
    (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (h7 : 2 ≤ w.r0.total) (hd : d = 9)
    (hc : w.r3.count+w.r4.count+w.r6.count+w.r7.count+w.r0.count+w.r1.count+
      w.r2.count+w.r5.count = 22)
    (hsi : singles w ≤ 2) (hp : passes d w = true) : False := by
  have hs := shape0 (r:=w.r0) (ht 0 (by decide))
  have he : w.r0.total = w.r0.a := congrArg Row.total hs.symm
  have ha : w.r0.a ≤ directCap d (part0 w) 0 0 := by
    rw [direct0]
    exact capacity_le (by decide) (partials w).1 hp 0 (by decide)
  have hbgt := budget_bound ht hw hF hp
  have hbase : 2 ≤ w.r0.a := by omega
  have hb1 := count_le w.r1
  have hb2 := count_le w.r2
  have hc1 := positive_count h1
  have hc2 := positive_count h2
  have hfull : w.r3.singles+w.r4.singles+w.r6.singles+w.r7.singles+
      w.r1.singles+w.r2.singles ≤ 2 := by unfold singles at hsi; omega

  unfold completeOccupied at h
  dsimp only at h
  have h := skip_false h (by omega)
  have h := each_true h (le_min ha (by omega))
  rw [show d+1-w.r0.a = w.r1.total+w.r2.total+w.r5.total by omega,hs] at h
  have h := skip_false h (not_lt.mpr hbase)
  have hn0 : w.r0.count = 1 := by
    rw [← hs]
    simp [put0,Row.count,show w.r0.a ≠ 0 by omega]
  exact done1 h (by omega) ht h1 h2 h5 (by omega) hsi hp


end Erdos699.Peaks.Eight.Quint.Nonic
