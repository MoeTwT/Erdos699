module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetDirect2070717677
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # An exclusion on rows two, six and seven -/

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

def gDirect2070717677 (u : Bool) : TripleHoles := if u then ({2},∅,{0,1,6,7}) else ({0},∅,{0,1,6,7})

private def wDirect2070717677 (u : Bool) : Plan :=
  if u then ⟨[38, 26, 24, 30, 24, 9, 17, 23],[9, 4, 1, 0],[7, 5, 4, 0]⟩
  else ⟨[38, 26, 24, 30, 24, 9, 17, 23],[7, 5, 4, 0],[9, 4, 1, 0]⟩

private def tDirect2070717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(108,118),(120,183),(36,273)]) (.tip 6 [(108,236),(120,183),(36,207)])) (.tip 6 [(144,758),(54,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(90,736),(54,94)]) (.tip 6 [(90,730),(54,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(144,717),(84,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(144,86),(30,79),(54,75)]) (.cut 73 ⟨704053,0,809613,0⟩ (.tip 6 [(144,88),(30,79),(54,73)]) null (.tip 6 [(144,87),(30,79),(54,75)]) null)) (.tip 6 [(156,79),(54,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(144,89),(84,653)]) null (.tip 6 [(144,706),(30,78),(54,75)]) null) (.tip 6 [(144,706),(30,79),(54,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(156,670),(54,74)]) null (.tip 6 [(54,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(90,145),(138,91),(54,94)]) (.tip 6 [(72,166),(156,719),(54,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(90,4),(54,94)]) (.tip 6 [(90,736),(138,17),(54,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(72,4),(156,162)]) (.tip 6 [(72,4),(156,0),(54,94)]) null null) null)) null null (.cut 72 ⟨768236,0,728602,0⟩ (.tip 6 [(156,162),(54,94)]) null (.tip 6 [(156,162),(54,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(90,730),(54,94)]) (.tip 6 [(72,25),(156,731),(54,94)])) (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 96 ⟨0,674603,755990,0⟩ null (.tip 6 [(72,736),(156,756),(54,94)]) (.tip 6 [(72,736),(156,756),(54,94)]) null) (.tip 6 [(72,730),(156,756),(54,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(144,730)]) (.tip 6 [(72,25),(156,731)])) null (.tip 6 [(54,94)]) null) (.tip 6 [(156,756),(54,94)]) null)) null) null (.tip 6 [(90,736),(54,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(72,736),(156,727),(54,94)]) (.tip 6 [(72,672),(156,162),(54,94)]) null) null (.cut 94 ⟨744547,0,0,682365⟩ (.tip 6 [(156,162),(54,94)]) null null (.tip 6 [(156,162),(54,94)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(126,145),(102,744),(54,93)]) (.tip 6 [(126,145),(102,150),(54,93)]) null) (.cut 94 ⟨724902,0,0,702011⟩ (.tip 6 [(144,145),(54,9)]) null null (.tip 6 [(54,94)])) null null) (.tip 6 [(72,84),(156,752),(54,94)]) null) null))

private theorem validDirect2070717677 : ProductTree.inspect HighTotal.rows
    ⟨9,26,38,24⟩ 69830203 ⟨800899,820199,833899,844599⟩ tDirect2070717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedDirect2070717677 : blockedThree 2 n j gDirect2070717677 :=
  rejectThree hij hj hbad hr 2 gDirect2070717677 Direct2070717677.sample wDirect2070717677 91001827 69830203
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validDirect2070717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Direct2070717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
