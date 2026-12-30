module

public import Erdos699.EightJetLater5272Price

/-! # Linked positions in the fifth and seventh rows

In placement 5102, each of the two central positions on row five must be
marked if the corresponding position on a flank of row seven is missing.
The two implications hold for arbitrary strong-mark totals.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr

theorem fifth_seventh :
    (2 ∈ strongMarks n j 5 ∨ 2 ∈ strongMarks n j 7) ∧
    (3 ∈ strongMarks n j 5 ∨ 5 ∈ strongMarks n j 7) := by
  have h2 := strong_sub_grid hij hj hbad (by decide : 2 < 8)
  have h5 := strong_sub_grid hij hj hbad (by decide : 5 < 8)
  have h6 := strong_sub_grid hij hj hbad (by decide : 6 < 8)
  have h7 := strong_sub_grid hij hj hbad (by decide : 7 < 8)
  have hc := closedLater5272 hij hj hbad hr
  have drop {A B : Finset ℕ} {a : ℕ} (h : A ⊆ B) (ha : a ∉ A) : A ⊆ B \ {a} := by
    intro b hb
    exact mem_sdiff.mpr ⟨h hb, fun hba => ha ((mem_singleton.mp hba) ▸ hb)⟩
  constructor
  · by_contra! h
    exact hc false ⟨h2.trans (by decide +kernel), drop h5 h.1,
      h6.trans (by decide +kernel), drop h7 h.2⟩
  · by_contra! h
    exact hc true ⟨h2.trans (by decide +kernel), drop h5 h.1,
      h6.trans (by decide +kernel), drop h7 h.2⟩

theorem both_flanks_of_missing_middle
    (h2 : 2 ∉ strongMarks n j 5) (h3 : 3 ∉ strongMarks n j 5) :
    2 ∈ strongMarks n j 7 ∧ 5 ∈ strongMarks n j 7 := by
  obtain ⟨h,k⟩ := fifth_seventh hij hj hbad hr
  exact ⟨h.resolve_left h2, k.resolve_left h3⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
