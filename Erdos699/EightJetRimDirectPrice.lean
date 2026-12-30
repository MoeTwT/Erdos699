module

public import Erdos699.EightJetRimRules
public import Erdos699.EightJetRim606670717677
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Excluding the last configuration on rows six and seven -/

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

private def null : ProductTree.Branch := .tip 1 []

def g606670717677 (u : Bool) : Holes := if u then ({0,6},{0,1,6,7}) else ({0,6},{0,1,6,7})

private def w606670717677 (u : Bool) : Plan :=
  if u then ⟨[19,11,8,17,14,4,13,17],[1,0,1,0],[1,0,1,0]⟩
  else ⟨[19,11,8,17,14,4,13,17],[1,0,1,0],[1,0,1,0]⟩

private def t606670717677 : ProductTree.Branch := (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 672 ⟨0,0,736338,703498⟩ null null (.cut 84 ⟨0,0,608171,734653⟩ null null (.tip 6 [(24,758),(24,94)]) (.tip 6 [(24,736),(66,162),(24,94)])) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(48,726),(66,670)]) (.tip 6 [(48,86),(42,79),(24,76)])) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(48,89),(66,653)]) (.tip 6 [(48,706),(42,79),(24,76)]) null)) null (.cut 61 ⟨720274,0,782027,0⟩ (.tip 6 [(48,726),(42,79),(24,75)]) null (.tip 6 [(24,730),(66,670),(24,94)]) null) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(48,730),(66,731)]) null (.tip 6 [(24,736),(24,94)]) null) (.tip 6 [(24,736),(66,727),(24,94)]) null) null)) (.cut 84 ⟨0,0,608171,734653⟩ null null (.tip 6 [(48,758),(42,183),(24,93)]) (.cut 705 ⟨0,748165,628844,0⟩ null (.tip 6 [(48,145),(42,150),(24,93)]) (.tip 6 [(24,84),(66,752),(24,94)]) null)) null)

private theorem valid606670717677 : ProductTree.inspect HighTotal.rows
    ⟨4,11,19,8⟩ 30817135 ⟨800899,820199,833899,844599⟩ t606670717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606670717677 : blocked n j g606670717677 :=
  reject hij hj hbad hr g606670717677 Rim606670717677.sample w606670717677 68001827 30817135
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606670717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim606670717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
