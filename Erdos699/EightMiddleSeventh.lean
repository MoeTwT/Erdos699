module

public import Erdos699.EightJetLater505154556066707176Price

/-! # A condition on the ends of row seven in placement 5102

If all strong marks of row five lie in its central pair and row six has no
strong endpoint, then row seven contains a mark at 1 or 6, or has both
endpoints marked. This does not require a hypothesis on the total count.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
theorem seventh_of_middle (h5 : strongMarks n j 5 ⊆ {2,3})
    (h6 : strongMarks n j 6 ⊆ {1,2,3,4,5}) :
    1 ∈ strongMarks n j 7 ∨ 6 ∈ strongMarks n j 7 ∨
      (0 ∈ strongMarks n j 7 ∧ 7 ∈ strongMarks n j 7) := by
  have h2 := strong_sub_grid hij hj hbad (by decide : 2 < 8)
  have h7 := strong_sub_grid hij hj hbad (by decide : 7 < 8)
  have hc := closedLater505154556066707176 hij hj hbad hr
  by_cases h1 : 1 ∈ strongMarks n j 7
  · exact Or.inl h1
  by_cases hs : 6 ∈ strongMarks n j 7
  · exact Or.inr (Or.inl hs)
  right
  right
  constructor
  · by_contra h0
    refine hc false ⟨h2.trans (by decide +kernel), h5.trans (by decide +kernel),
      h6.trans (by decide +kernel), ?_⟩
    change strongMarks n j 7 ⊆ range 8 \ {0,1,6}
    intro s h
    refine mem_sdiff.mpr ⟨h7 h, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact h0 h
    · exact h1 h
    · exact hs h
  · by_contra he
    refine hc true ⟨h2.trans (by decide +kernel), h5.trans (by decide +kernel),
      h6.trans (by decide +kernel), ?_⟩
    change strongMarks n j 7 ⊆ range 8 \ {1,6,7}
    intro s h
    refine mem_sdiff.mpr ⟨h7 h, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact h1 h
    · exact hs h
    · exact he h

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
