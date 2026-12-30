module

public import Erdos699.EightJetCountBridge
public import Erdos699.EightTwentySix5102

/-! # Reduction to four row inequalities and the pattern 12245255 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem twenty_seven_of_rows
    (h1 : strongMarks n j 1 = range 2)
    (h4 : strongMarks n j 4 = range 5)
    (h67 : (strongMarks n j 6).card ≤ 4 → 6 ≤ (strongMarks n j 7).card)
    (h26 : (strongMarks n j 2).card ≤ 2 → 5 ≤ (strongMarks n j 6).card)
    (h27 : (strongMarks n j 2).card ≤ 2 → (strongMarks n j 6).card ≤ 6 →
      5 ≤ (strongMarks n j 7).card)
    (h57 : (strongMarks n j 5).card ≤ 2 → (strongMarks n j 6).card ≤ 5 →
      5 ≤ (strongMarks n j 7).card)
    (h2555 : (strongMarks n j 2).card ≤ 2 → (strongMarks n j 5).card ≤ 2 →
      (strongMarks n j 6).card ≤ 5 → (strongMarks n j 7).card ≤ 5 → False) :
    27 ≤ strongCount n j := by
  have h0 := strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide : 0 < 8)
  have h3 := four_each hij hj hbad hr (by decide : 3 ∈ frees)
  have h6 := four_each hij hj hbad hr (by decide : 6 ∈ frees)
  have h7 := four_each hij hj hbad hr (by decide : 7 ∈ frees)
  simp only [rowPoints_card] at h3 h6 h7
  have hc : Constraints (strongMarks n j 2).card (strongMarks n j 5).card
      (strongMarks n j 6).card (strongMarks n j 7).card :=
    ⟨Projected.SingleRow.two_two hij hj hbad hr, Projected.SingleRow.five_two hij hj hbad hr,
      h6, h7, h67, h26, h27, h57⟩
  rcases hc.equality_or_fifteen with ⟨ha,hb,he,hf⟩|hs
  · exact (h2555 ha.le hb.le he.le hf.le).elim
  simp only [strongCount, sum_range_succ, sum_range_zero, h1, h4, card_range]
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
