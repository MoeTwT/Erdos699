module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetExcludeC
import all Erdos699.EightJetSampleC
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The existing degree fifty example also excludes all smaller supports -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
theorem closedNarrowSample : blockedFour n j gNarrowSample :=
  rejectFour hij hj hbad hr gNarrowSample ExampleC.sample SampleC.pattern 50001827 48858847
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 SampleC.valid)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => ExampleC.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
