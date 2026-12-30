module

public import Erdos699.EightJetHoles4
public import Erdos699.EightJetRisePrices

/-! # Four or fewer strong marks in row six force seven in row seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
theorem four_seven (h6 : (strongMarks n j 6).card ≤ 4) :
    7 ≤ (strongMarks n j 7).card :=
  seven_of_six_holes hij hj hbad hr
    (riseClosed606165 hij hj hbad hr)
    (closed60616672 hij hj hbad hr)
    (closed60616675 hij hj hbad hr)
    (riseClosed60616671 hij hj hbad hr)
    (riseClosed60616676 hij hj hbad hr)
    (riseClosed6061667077 hij hj hbad hr)
    h6

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
