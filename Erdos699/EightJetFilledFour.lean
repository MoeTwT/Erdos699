module

public import Erdos699.EightJetFill40Price
public import Erdos699.EightJetFill41Price
public import Erdos699.EightJetStrongFour

/-! # All five sites on row four are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots
set_option Elab.async false

theorem fourth {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    strongMarks n j 4 = range 5 := by
  obtain ⟨h0,h4⟩ := pair40 hij hj hbad hr
  obtain ⟨h1,h3⟩ := pair41 hij hj hbad hr
  apply Subset.antisymm (strong_sub_grid hij hj hbad (by decide : 4 < 8))
  intro s hs
  have ht : s < 5 := mem_range.mp hs
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega)
    with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact CentralFour.central hij hj hbad hr
  · exact h3
  · exact h4

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
