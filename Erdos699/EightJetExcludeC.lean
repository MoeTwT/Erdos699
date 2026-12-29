module

public import Erdos699.EightJetSampleC
public import Erdos699.EightJetExampleC

/-! # Exclusion of the two reflected support layouts for the degree fifty sample -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SampleC
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction

set_option Elab.async false
set_option exponentiation.threshold 2000000000

theorem deny {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (flip : Bool) (hm : ∀ t < 8, strongMarks n j t = layout flip t) : False :=
  deny_of_cap hij hj hbad hr flip hm fun _ hl hln =>
    ExampleC.bound hl hln (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SampleC
