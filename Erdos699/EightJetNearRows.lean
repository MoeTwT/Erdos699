module

public import Erdos699.EightJetNearPrice0
public import Erdos699.EightJetNearPrice1
public import Erdos699.EightJetNearPrice2

/-! # One of the first two positive rows has all its strong marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots
set_option Elab.async false

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem first_or_second :
    strongMarks n j 1 = range 2 ∨ strongMarks n j 2 = range 3 := by
  have fill (h0 : 0 ∈ strongMarks n j 2) (h1 : 1 ∈ strongMarks n j 2)
      (h2 : 2 ∈ strongMarks n j 2) : strongMarks n j 2 = range 3 := by
    apply Subset.antisymm (strong_sub_grid hij hj hbad (by decide : 2 < 8))
    intro s hs
    have ht : s < 3 := mem_range.mp hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
  have p := pair0 hij hj hbad hr
  have q := pair1 hij hj hbad hr
  have r := pair2 hij hj hbad hr
  by_cases h0 : 0 ∈ strongMarks n j 1
  · by_cases h1 : 1 ∈ strongMarks n j 1
    · left
      apply Subset.antisymm (strong_sub_grid hij hj hbad (by decide : 1 < 8))
      intro s hs
      have ht : s < 2 := mem_range.mp hs
      rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
      · exact h0
      · exact h1
    · exact Or.inr (fill ((r true).resolve_left h1)
        ((q true).resolve_left h1) ((p true).resolve_left h1))
  · exact Or.inr (fill ((p false).resolve_left h0)
      ((q false).resolve_left h0) ((r false).resolve_left h0))

theorem card_first_or_second :
    (strongMarks n j 1).card = 2 ∨ (strongMarks n j 2).card = 3 := by
  rcases first_or_second hij hj hbad hr with h|h
  · exact Or.inl (by rw [h, card_range])
  · exact Or.inr (by rw [h, card_range])

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
