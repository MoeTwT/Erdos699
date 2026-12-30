module

public import Erdos699.EightJetFill10Price

/-! # Both sites on row one are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots
set_option Elab.async false

theorem first {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    strongMarks n j 1 = range 2 := by
  obtain ⟨h0,h1⟩ := pair10 hij hj hbad hr
  apply Subset.antisymm (strong_sub_grid hij hj hbad (by decide : 1 < 8))
  intro s hs
  have ht : s < 2 := mem_range.mp hs
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact h0
  · exact h1

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
