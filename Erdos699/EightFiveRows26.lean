module

public import Erdos699.EightSevenRows26
public import Erdos699.EightJetFilledOne

/-! # Row counts at twenty-six marks after filling row one -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def fiveRows26 : List Rows :=
  sevenRows26.filter fun q => decide (q.r1 = 2)

theorem five_rows_list : fiveRows26 =
    [⟨1,2,2,4,5,2,4,6⟩, ⟨1,2,2,4,5,2,5,5⟩, ⟨1,2,2,4,5,2,6,4⟩,
     ⟨1,2,2,4,5,3,5,4⟩, ⟨1,2,3,4,5,2,5,4⟩] := by decide +kernel

theorem five_rows_size : fiveRows26.length = 5 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem five_rows_at_26 : counts n j ∈ fiveRows26 := by
  have h : (strongMarks n j 1).card = 2 := by
    rw [Projected.FilledRows.first hij hj hbad hr, card_range]
  simp only [← rowPoints_card] at h
  exact List.mem_filter.mpr ⟨seven_rows_at_26 hij hj hbad hr ht,decide_eq_true h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
