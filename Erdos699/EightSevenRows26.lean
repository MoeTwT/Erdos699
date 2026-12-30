module

public import Erdos699.EightFullFourth26
public import Erdos699.EightPairedRows26

/-! # Row counts at twenty-six marks using rows four, six and seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def sevenRows26 : List Rows :=
  fullFourth26.filter fun q => decide (q.r6 ≤ 4 → 6 ≤ q.r7)

theorem seven_rows_size : sevenRows26.length = 7 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem seven_rows_at_26 : counts n j ∈ sevenRows26 := by
  have h := Projected.Gaps.six_seven hij hj hbad hr
  simp only [← rowPoints_card] at h
  exact List.mem_filter.mpr ⟨full_fourth_at_26 hij hj hbad hr ht,decide_eq_true h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
