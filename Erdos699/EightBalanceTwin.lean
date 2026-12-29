module

public import Erdos699.EightBalanceTwoCounts
public import Erdos699.EightClippedSingleton
import Mathlib.Tactic.IntervalCases

/-! # The only possible support counts left by the singleton and row bounds -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 25)
include hij hj hbad hr ht

theorem only_twin : counts n j = ⟨1,2,2,4,5,1,5,5⟩ := by
  rcases two_counts hij hj hbad hr ht with h|h
  · exfalso
    apply Projected.no_12145255 hij hj hbad hr ht.le
    intro t ht'
    rw [← rowPoints_card]
    interval_cases t
    · exact congrArg Rows.r0 h
    · exact congrArg Rows.r1 h
    · exact congrArg Rows.r2 h
    · exact congrArg Rows.r3 h
    · exact congrArg Rows.r4 h
    · exact congrArg Rows.r5 h
    · exact congrArg Rows.r6 h
    · exact congrArg Rows.r7 h
  · exact h

theorem twin_counts :
    (strongMarks n j 0).card = 1 ∧
    (strongMarks n j 1).card = 2 ∧
    (strongMarks n j 2).card = 2 ∧
    (strongMarks n j 3).card = 4 ∧
    (strongMarks n j 4).card = 5 ∧
    (strongMarks n j 5).card = 1 ∧
    (strongMarks n j 6).card = 5 ∧
    (strongMarks n j 7).card = 5 := by
  have h := only_twin hij hj hbad hr ht
  simp only [← rowPoints_card]
  exact ⟨congrArg Rows.r0 h,
    congrArg Rows.r1 h,
    congrArg Rows.r2 h,
    congrArg Rows.r3 h,
    congrArg Rows.r4 h,
    congrArg Rows.r5 h,
    congrArg Rows.r6 h,
    congrArg Rows.r7 h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
