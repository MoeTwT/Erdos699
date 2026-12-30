module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow2061707177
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

private def wNarrow2061707177 (u : Bool) : Plan :=
  if u then ⟨[44, 34, 30, 33, 26, 13, 21, 19],[16, 12, 6, 4],[12, 6, 6, 1]⟩
  else ⟨[44, 34, 30, 33, 26, 13, 21, 19],[12, 6, 6, 1],[16, 12, 6, 4]⟩

private def tNarrow2061707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 197 ⟨623017,791511,0,824681⟩ (.tip 6 [(120,118),(144,183),(60,273)]) (.tip 6 [(180,118),(78,114)]) null (.tip 6 [(102,747),(126,183),(78,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(180,236),(84,170),(78,114)]) (.tip 6 [(102,236),(126,183),(78,207)]) null)) (.cut 141 ⟨713600,0,0,807250⟩ (.tip 6 [(180,758),(78,93)]) null null (.tip 6 [(180,236),(78,93)])) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(102,736),(78,94)]) (.cut 94 ⟨746936,0,0,679976⟩ (.tip 6 [(102,730),(78,94)]) null null (.tip 6 [(78,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803637,670774⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(180,717),(84,670)]) (.tip 6 [(186,79),(78,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(180,86),(6,79),(78,75)]) (.tip 6 [(186,79),(78,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(180,89),(6,653),(78,75)]) (.tip 6 [(180,706),(6,79),(78,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(186,670),(78,74)]) null (.tip 6 [(78,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(180,145),(84,91),(78,8)]) (.tip 6 [(102,145),(78,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(180,166),(84,719),(78,9)]) null null (.tip 6 [(204,719),(78,94)])) (.tip 6 [(60,29),(204,719),(78,94)])) (.tip 6 [(60,166),(204,719),(78,94)]) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(102,30),(78,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(102,736),(78,94)]) (.tip 6 [(78,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(138,30),(126,0),(78,34)]) (.tip 6 [(60,30),(204,0),(78,94)]) null null) (.tip 6 [(204,719),(78,94)]) null) null))) null null (.cut 72 ⟨769713,0,727124,0⟩ (.tip 6 [(204,162),(78,94)]) null (.tip 6 [(204,162),(78,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(102,730),(78,94)]) (.tip 6 [(60,25),(204,731),(78,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(102,730),(78,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(180,730)]) (.tip 6 [(60,25),(204,731)])) null (.tip 6 [(78,94)]) null)) (.cut 730 ⟨0,0,760156,697859⟩ null null (.cut 96 ⟨0,674631,755962,0⟩ null (.tip 6 [(60,730),(204,756),(78,94)]) (.tip 6 [(60,736),(204,756),(78,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(102,730),(162,756),(78,94)]) (.tip 6 [(204,756),(78,94)]) null)) null) null) null (.cut 94 ⟨746841,0,0,680072⟩ (.tip 6 [(102,736),(78,94)]) null null (.tip 6 [(78,72)])) null) (.cut 94 ⟨746841,0,0,680072⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(102,736),(78,94)]) (.tip 6 [(102,736),(162,19),(78,94)]) null) (.tip 6 [(60,672),(204,162),(78,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(204,727),(78,94)]) null (.tip 6 [(204,162),(18,94),(60,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(138,145),(126,744),(78,732)]) (.tip 6 [(180,145),(84,91),(78,93)]) null null) (.cut 77 ⟨0,732656,691529,0⟩ null (.tip 6 [(138,145),(126,77),(78,93)]) (.tip 6 [(138,84),(126,150),(78,93)]) null) null) (.cut 94 ⟨725105,0,0,701809⟩ (.tip 6 [(180,145),(78,9)]) null null (.tip 6 [(78,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(204,752)]) (.tip 6 [(138,84),(126,705),(78,93)]) null null) null) null))

private theorem validNarrow2061707177 : ProductTree.inspect HighTotal.rows
    ⟨13,34,44,30⟩ 86895847 ⟨800899,820199,833899,844599⟩ tNarrow2061707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow2061707177 : blockedThree 2 n j gNarrow2061707177 :=
  rejectThree hij hj hbad hr 2 gNarrow2061707177 Narrow2061707177.sample wNarrow2061707177 70001827 86895847
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow2061707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow2061707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
