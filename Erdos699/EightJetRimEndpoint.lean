module

public import Erdos699.EightJetRimLeft
public import Erdos699.EightJetRimRight
public import Erdos699.EightJetRimOuter
public import Erdos699.EightJetRimEndpointRule

/-! # Six or fewer strong marks in row six force five in row seven -/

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
theorem rimEndpointSeven (hu : (strongMarks n j 6).card ≤ 6) :
    5 ≤ (strongMarks n j 7).card := by
  refine boundSevenAtSix hij hj hbad hr ?_ hu
  simp only [rimBoth,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closed62707176 hij hj hbad hr,
    closed717276 hij hj hbad hr,
    closed70717277 hij hj hbad hr,
    closed6170717677 hij hj hbad hr,
    closed70717577 hij hj hbad hr, fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
