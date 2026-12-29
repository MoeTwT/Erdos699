module

public import Erdos699.EightDoubleSlots
public import Erdos699.EightDoubleEngine
public import Erdos699.EightWideLineGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The simple-point filter for the four free rows -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem Row.singles_eq (r : Row) :
    r.singles = ((range 8).filter fun i => r.get i = 1).card := by
  rw [Finset.card_filter]
  simp [sum_range_succ, Row.singles, Row.get]

theorem Row.singles_zero {r : Row} (h : ∀ i < 8, r.get i ≠ 1) : r.singles = 0 := by
  rw [Row.singles_eq, card_eq_zero]
  exact eq_empty_of_forall_notMem fun i hi =>
    h i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2

theorem singles_le {r : Row} {S : Finset (ℕ × ℕ)} {t : ℕ}
    (h : ∀ i < 8, r.get i = 1 → (t,i) ∈ S) : r.singles ≤ sectionSize S t := by
  rw [Row.singles_eq]
  apply card_le_card
  intro i hi
  obtain ⟨hr,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hr, h i (mem_range.mp hr) he⟩

private theorem restrict_singles {S : Finset (ℕ × ℕ)} (hs : Rich S)
    {t u v w a b c d : ℕ} (htu : t ≠ u) (htv : t ≠ v) (htw : t ≠ w)
    (huv : u ≠ v) (huw : u ≠ w)
    (ha : a ≤ sectionSize S t) (hb : b ≤ sectionSize S u)
    (hc : c ≤ sectionSize S v) (hd : d ≤ sectionSize S w) :
    a ≤ 1 ∨ b = 0 ∨ a+b+c+d ≤ 3 := by
  by_cases h : 1 < a ∧ 0 < b
  · have ha' := h.1.trans_le ha
    have hb' := h.2.trans_le hb
    have hh : a ≤ 2 := le_of_not_gt fun hn => hs.three_one htu (hn.trans_le ha) hb'
    have hi : b ≤ 1 := le_of_not_gt fun hn => hs.two_pairs htu ha' (hn.trans_le hb)
    have hj : c ≤ 0 := le_of_not_gt fun hn => hs.three_rows htu htv huv ha' hb' (hn.trans_le hc)
    have hk : d ≤ 0 := le_of_not_gt fun hn => hs.three_rows htu htw huw ha' hb' (hn.trans_le hd)
    omega
  omega

theorem Rich.pattern {S : Finset (ℕ × ℕ)} (hs : Rich S) {w : Grid}
    (high : ∀ t ∈ ([3,4,6,7] : List ℕ), ∀ i < 8, (w.get t).get i = 1 → (t,i) ∈ S) :
    simplePattern w.r3 w.r4 w.r6 w.r7 = true := by
  have ha : w.r3.singles ≤ sectionSize S 3 := singles_le (high 3 (by decide))
  have hb : w.r4.singles ≤ sectionSize S 4 := singles_le (high 4 (by decide))
  have hc : w.r6.singles ≤ sectionSize S 6 := singles_le (high 6 (by decide))
  have hd : w.r7.singles ≤ sectionSize S 7 := singles_le (high 7 (by decide))
  have hab := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) ha hb hc hd
  have hac := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) ha hc hb hd
  have had := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) ha hd hb hc
  have hba := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hb ha hc hd
  have hbc := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hb hc ha hd
  have hbd := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hb hd ha hc
  have hca := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hc ha hb hd
  have hcb := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hc hb ha hd
  have hcd := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hc hd ha hb
  have hda := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hd ha hb hc
  have hdb := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hd hb ha hc
  have hdc := restrict_singles hs (by decide) (by decide) (by decide) (by decide) (by decide) hd hc ha hb
  simp only [simplePattern, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

end Erdos699.Peaks.Eight.Quint.Wide
