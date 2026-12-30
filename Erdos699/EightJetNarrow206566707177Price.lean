module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206566707177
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

private def wNarrow206566707177 (u : Bool) : Plan :=
  if u then ⟨[39, 30, 27, 30, 24, 11, 20, 18],[11, 7, 3, 1],[11, 8, 6, 2]⟩
  else ⟨[39, 30, 27, 30, 24, 11, 20, 18],[11, 8, 6, 2],[11, 7, 3, 1]⟩

private def tNarrow206566707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 216 ⟨622456,790236,0,826226⟩ (.tip 6 [(108,118),(126,183),(54,273)]) (.tip 6 [(162,118),(66,114)]) null (.tip 6 [(96,747),(114,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(162,236),(72,170),(66,114)]) (.tip 6 [(96,236),(114,183),(66,207)]) null)) (.cut 141 ⟨713600,0,0,807250⟩ (.tip 6 [(162,758),(66,93)]) null null (.tip 6 [(162,236),(66,93)])) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(96,736),(66,94)]) (.tip 6 [(96,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803548,670863⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(162,717),(72,670)]) (.tip 6 [(168,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(162,86),(6,79),(66,75)]) (.tip 6 [(168,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(162,89),(6,653),(66,75)]) (.tip 6 [(162,706),(6,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(168,670),(66,74)]) null (.tip 6 [(66,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(96,145),(138,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(54,166),(180,719)]) (.tip 6 [(96,166),(66,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(96,4),(66,94)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(162,736),(72,17)]) null null (.tip 6 [(180,17),(66,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(54,4),(180,719),(66,94)]) (.tip 6 [(54,31),(180,0),(66,94)])) (.tip 6 [(180,719),(66,94)]) null) null)) null null (.cut 72 ⟨769387,0,727450,0⟩ (.tip 6 [(180,162),(66,94)]) null (.tip 6 [(180,162),(66,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730),(66,94)]) (.tip 6 [(54,25),(180,731),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(96,730),(66,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(162,730),(72,731)]) null (.tip 6 [(66,94)]) null)) (.cut 730 ⟨0,0,760121,697894⟩ null null (.cut 96 ⟨0,674640,755953,0⟩ null (.tip 6 [(54,730),(180,756),(66,94)]) (.tip 6 [(54,736),(180,756),(66,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(96,730),(138,756),(66,94)]) (.tip 6 [(180,756),(66,94)]) null)) null) null) null (.cut 94 ⟨745846,0,0,681068⟩ (.tip 6 [(96,736),(66,94)]) null null (.tip 6 [(66,72)])) null) (.cut 94 ⟨745846,0,0,681068⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(180,727),(66,94)]) (.tip 6 [(54,672),(180,162),(66,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(180,727),(66,94)]) null (.tip 6 [(180,162),(12,94),(54,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(120,145),(114,744),(66,732)]) (.tip 6 [(162,145),(72,91),(66,93)]) null null) (.cut 77 ⟨0,732625,691560,0⟩ null (.tip 6 [(120,145),(114,77),(66,93)]) (.tip 6 [(120,84),(114,150),(66,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(162,145),(66,9)]) null null (.tip 6 [(66,94)])) null null) (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(54,84),(180,752)]) (.tip 6 [(120,84),(114,705),(66,93)]) null null) null) null))

private theorem validNarrow206566707177 : ProductTree.inspect HighTotal.rows
    ⟨11,30,39,27⟩ 76878085 ⟨800899,820199,833899,844599⟩ tNarrow206566707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206566707177 : blockedThree 2 n j gNarrow206566707177 :=
  rejectThree hij hj hbad hr 2 gNarrow206566707177 Narrow206566707177.sample wNarrow206566707177 73001827 76878085
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206566707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206566707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
