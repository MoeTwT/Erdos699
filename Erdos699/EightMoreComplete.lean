module

public import Erdos699.EightMoreOccupied

/-! # Completeness of the occupied row enumeration -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private def part0 (w : Grid) : Grid := ⟨blank,blank,blank,w.r3,w.r4,blank,w.r6,w.r7⟩
private def part1 (w : Grid) : Grid := {part0 w with r0 := w.r0}
private def part2 (w : Grid) : Grid := {part1 w with r1 := w.r1}
private def part5 (w : Grid) : Grid := {part2 w with r2 := w.r2}

private theorem partials (w : Grid) :
    PartialAt (part0 w) w 0 ∧ PartialAt (part1 w) w 1 ∧
    PartialAt (part2 w) w 2 ∧ PartialAt (part5 w) w 5 := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  all_goals
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem positive_count {r : Row} (h : 1 ≤ r.total) : 1 ≤ r.count := by
  by_cases h0 : r.count = 0
  · simp [Row.count] at h0
    unfold Row.total at h
    omega
  omega

private theorem shape0 {r : Row} (h : ∀ i, 0 < i → i < 8 → r.get i = 0) :
    put0 r.a = r := by
  cases r
  simp only [put0,Row.mk.injEq]
  exact ⟨trivial,(h 1 (by decide) (by decide)).symm,(h 2 (by decide) (by decide)).symm,
    (h 3 (by decide) (by decide)).symm,(h 4 (by decide) (by decide)).symm,
    (h 5 (by decide) (by decide)).symm,(h 6 (by decide) (by decide)).symm,
    (h 7 (by decide) (by decide)).symm⟩

private theorem shape1 {r : Row} (h : ∀ i, 1 < i → i < 8 → r.get i = 0) :
    put1 r.a r.b = r := by
  cases r
  simp only [put1,Row.mk.injEq]
  exact ⟨trivial,trivial,(h 2 (by decide) (by decide)).symm,(h 3 (by decide) (by decide)).symm,
    (h 4 (by decide) (by decide)).symm,(h 5 (by decide) (by decide)).symm,
    (h 6 (by decide) (by decide)).symm,(h 7 (by decide) (by decide)).symm⟩

private theorem shape2 {r : Row} (h : ∀ i, 2 < i → i < 8 → r.get i = 0) :
    put2 r.a r.b r.c = r := by
  cases r
  simp only [put2,Row.mk.injEq]
  exact ⟨trivial,trivial,trivial,(h 3 (by decide) (by decide)).symm,(h 4 (by decide) (by decide)).symm,
    (h 5 (by decide) (by decide)).symm,(h 6 (by decide) (by decide)).symm,
    (h 7 (by decide) (by decide)).symm⟩

private theorem shape5 {r : Row} (h : ∀ i, 5 < i → i < 8 → r.get i = 0) :
    put5 r.a r.b r.c r.d r.e r.f = r := by
  cases r
  simp only [put5,Row.mk.injEq]
  exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,(h 6 (by decide) (by decide)).symm,
    (h 7 (by decide) (by decide)).symm⟩

private theorem final_row {d m : ℕ} {w : Grid}
    (h : occupied5 d w.r5.total m (part5 w) = true)
    (ht : ∀ i, 5 < i → i < 8 → w.r5.get i = 0)
    (hc : m+w.r5.count ≤ 21) (hp : passes d w = true) : False := by
  have hs := shape5 ht
  have he : w.r5.total = w.r5.a+w.r5.b+w.r5.c+w.r5.d+w.r5.e+w.r5.f :=
    congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.2 hp
  have ha : w.r5.a ≤ capacity d (part5 w) 5 0 := hcap 0 (by decide)
  have hb : w.r5.b ≤ capacity d (part5 w) 5 1 := hcap 1 (by decide)
  have hc' : w.r5.c ≤ capacity d (part5 w) 5 2 := hcap 2 (by decide)
  have hd : w.r5.d ≤ capacity d (part5 w) 5 3 := hcap 3 (by decide)
  have he' : w.r5.e ≤ capacity d (part5 w) 5 4 := hcap 4 (by decide)
  have hf : w.r5.f ≤ capacity d (part5 w) 5 5 := hcap 5 (by decide)
  unfold occupied5 at h
  dsimp only at h
  have h := skip_false h (by omega)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  have h := each_true h (le_min hd (by omega))
  have h := each_true h (le_min he' (by omega))
  rw [show w.r5.total-w.r5.a-w.r5.b-w.r5.c-w.r5.d-w.r5.e = w.r5.f by omega, hs] at h
  have heq : {part5 w with r5 := w.r5} = w := rfl
  simp [heq, hp, not_lt.mpr hc, not_lt.mpr hf] at h

private theorem complete2 {d m : ℕ} {w : Grid}
    (h : occupied2 d (w.r2.total+w.r5.total) m (part2 w) = true)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (h8 : d = 8 → 2 ≤ w.r1.total ∨ (2 ≤ w.r2.total ∧ 2 ≤ w.r5.total))
    (hc : m+w.r2.count+w.r5.count ≤ 21) (hp : passes d w = true) : False := by
  have hs := shape2 (r:=w.r2) (ht 2 (by decide))
  have he : w.r2.total = w.r2.a+w.r2.b+w.r2.c := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.1 hp
  have ha : w.r2.a ≤ capacity d (part2 w) 2 0 := hcap 0 (by decide)
  have hb : w.r2.b ≤ capacity d (part2 w) 2 1 := hcap 1 (by decide)
  have hc' : w.r2.c ≤ capacity d (part2 w) 2 2 := hcap 2 (by decide)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  dsimp only at h
  rw [show w.r2.total+w.r5.total-w.r2.a-w.r2.b-w.r2.c = w.r5.total by omega, hs, ← he] at h
  have hr : (part2 w).r1 = w.r1 := rfl
  rw [hr] at h
  have hn := positive_count h5
  have h1 : ¬ (d = 8 ∧ w.r1.total < 2 ∧ (w.r2.total < 2 ∨ w.r5.total < 2)) := by omega
  have h3 : ¬ 21 < m+w.r2.count+1 := by omega
  simp only [show w.r2.total ≠ 0 by omega, h1, h3, decide_false, Bool.false_or] at h
  exact final_row h (ht 5 (by decide)) hc hp

private theorem complete1 {d m : ℕ} {w : Grid}
    (h : occupied1 d (w.r1.total+w.r2.total+w.r5.total) m (part1 w) = true)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (h8 : d = 8 → 2 ≤ w.r1.total ∨ (2 ≤ w.r2.total ∧ 2 ≤ w.r5.total))
    (hc : m+w.r1.count+w.r2.count+w.r5.count ≤ 21) (hp : passes d w = true) : False := by
  have hs := shape1 (r:=w.r1) (ht 1 (by decide))
  have he : w.r1.total = w.r1.a+w.r1.b := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.1 hp
  have ha : w.r1.a ≤ capacity d (part1 w) 1 0 := hcap 0 (by decide)
  have hb : w.r1.b ≤ capacity d (part1 w) 1 1 := hcap 1 (by decide)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  dsimp only at h
  rw [show w.r1.total+w.r2.total+w.r5.total-w.r1.a-w.r1.b = w.r2.total+w.r5.total by omega,
    hs, ← he] at h
  have hn2 := positive_count h2
  have hn5 := positive_count h5
  have h3 : ¬ 21 < m+w.r1.count+2 := by omega
  simp only [show w.r1.total ≠ 0 by omega, h3, decide_false, Bool.false_or] at h
  exact complete2 h ht h2 h5 h8 hc hp

theorem apply_occupied {d : ℕ} {w : Grid} (h : occupied d w.r3 w.r4 w.r6 w.r7 = true)
    (ht : ∀ t < 8, ∀ i, t < i → i < 8 → (w.get t).get i = 0)
    (hw : w.r0.total+w.r1.total+w.r2.total+w.r5.total = d+1)
    (h0 : 1 ≤ w.r0.total) (h1 : 1 ≤ w.r1.total) (h2 : 1 ≤ w.r2.total) (h5 : 1 ≤ w.r5.total)
    (h7 : 7 ≤ d → 2 ≤ w.r0.total)
    (h8 : d = 8 → 2 ≤ w.r1.total ∨ (2 ≤ w.r2.total ∧ 2 ≤ w.r5.total))
    (hc : w.r3.count+w.r4.count+w.r6.count+w.r7.count+w.r0.count+w.r1.count+
      w.r2.count+w.r5.count ≤ 21)
    (hp : passes d w = true) : False := by
  have hs := shape0 (r:=w.r0) (ht 0 (by decide))
  have he : w.r0.total = w.r0.a := congrArg Row.total hs.symm
  have ha : w.r0.a ≤ capacity d (part0 w) 0 0 :=
    capacity_le (by decide) (partials w).1 hp 0 (by decide)
  have h := each_true h (le_min ha (by omega))
  dsimp only at h
  rw [show d+1-w.r0.a = w.r1.total+w.r2.total+w.r5.total by omega,hs] at h
  have h3 : ¬ (7 ≤ d ∧ w.r0.a < 2) := by omega
  simp only [show w.r0.a ≠ 0 by omega,h3,decide_false,Bool.false_or] at h
  have hn0 := positive_count h0
  exact complete1 h ht h1 h2 h5 h8 (by omega) hp

end Erdos699.Peaks.Eight.Quint.Wide
