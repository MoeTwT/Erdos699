module

public import Erdos699.EightTwoRows26
public import Erdos699.EightJetTwoSix

/-! # Unique possible row vector at twenty-six marks in 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem unique_rows_at_26 : counts n j = ⟨1,2,2,4,5,2,5,5⟩ := by
  have h : ∀ q ∈ twoRows26, (q.r2 ≤ 2 → 5 ≤ q.r6) → q = ⟨1,2,2,4,5,2,5,5⟩ := by
    decide +kernel
  have h26 := Projected.Gaps.two_six hij hj hbad hr
  simp only [← rowPoints_card] at h26
  exact h _ (two_rows_at_26 hij hj hbad hr ht) h26

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
