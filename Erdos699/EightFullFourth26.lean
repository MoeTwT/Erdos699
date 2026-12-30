module

public import Erdos699.EightMiddleRows26
public import Erdos699.EightJetFilledFour

/-! # Row counts at twenty-six marks after filling row four -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def fullFourth26 : List Rows :=
  middleRows26.filter fun q => decide (q.r4 = 5)

theorem full_fourth_size : fullFourth26.length = 9 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem full_fourth_at_26 : counts n j ∈ fullFourth26 := by
  have h : (strongMarks n j 4).card = 5 := by
    rw [Projected.FilledRows.fourth hij hj hbad hr, card_range]
  simp only [← rowPoints_card] at h
  exact List.mem_filter.mpr ⟨middle_rows_at_26 hij hj hbad hr ht,decide_eq_true h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
