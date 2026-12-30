module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim216066707177
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # A reflected exclusion independent of the number of marks in row five -/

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

def g216066707177 (u : Bool) : TripleHoles := if u then ({1},{0,6},{0,6,7}) else ({1},{0,6},{0,1,7})

private def w216066707177 (u : Bool) : Plan :=
  if u then ⟨[37,26,25,30,24,9,21,20],[9,5,5,1],[7,2,4,0]⟩
  else ⟨[37,26,25,30,24,9,21,20],[7,2,4,0],[9,5,5,1]⟩

private def t216066707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(108,118),(114,183),(42,273)]) (.tip 6 [(108,236),(114,183),(42,207)])) (.tip 6 [(150,758),(54,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(96,736),(54,94)]) (.tip 6 [(96,730),(54,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803690,670721⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(150,717),(72,670)]) (.tip 6 [(12,86),(156,79),(54,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(150,86),(18,79),(54,75)]) (.tip 6 [(156,79),(54,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(150,89),(18,653),(54,75)]) (.tip 6 [(150,706),(18,79),(54,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(156,670),(54,74)]) null (.tip 6 [(54,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(96,145),(126,91),(54,94)]) (.tip 6 [(66,166),(156,719),(54,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(96,4),(54,94)]) (.tip 6 [(96,736),(126,17),(54,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(66,4),(156,162)]) (.tip 6 [(66,4),(156,0),(54,94)]) null null) null)) null null (.cut 72 ⟨768404,0,728434,0⟩ (.tip 6 [(156,162),(54,94)]) null (.tip 6 [(156,162),(54,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730),(54,94)]) (.tip 6 [(66,25),(156,731),(54,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(96,730),(54,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(150,730),(72,731)]) null (.tip 6 [(54,94)]) null)) (.cut 730 ⟨0,0,760177,697838⟩ null null (.tip 6 [(66,730),(156,756),(54,94)]) (.tip 6 [(66,730),(156,756),(54,94)])) null) null) null (.tip 6 [(96,736),(54,94)]) null) (.cut 94 ⟨743926,0,0,682987⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(66,736),(156,727),(54,94)]) (.tip 6 [(66,672),(156,162),(54,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(156,727),(54,94)]) null (.tip 6 [(156,162),(54,94)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(120,145),(102,744),(54,93)]) (.tip 6 [(120,145),(102,150),(54,93)]) null) (.cut 94 ⟨724902,0,0,702011⟩ (.tip 6 [(150,145),(54,9)]) null null (.tip 6 [(54,94)])) null null) (.tip 6 [(66,84),(156,752),(54,94)]) null) null))

private theorem valid216066707177 : ProductTree.inspect HighTotal.rows
    ⟨9,26,37,25⟩ 69824187 ⟨800899,820199,833899,844599⟩ t216066707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed216066707177 : blockedThree 2 n j g216066707177 :=
  rejectThree hij hj hbad hr 2 g216066707177 Rim216066707177.sample w216066707177 89001827 69824187
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid216066707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim216066707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
