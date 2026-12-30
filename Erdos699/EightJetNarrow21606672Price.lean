module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow21606672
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

private def wNarrow21606672 (u : Bool) : Plan :=
  if u then ⟨[65, 51, 45, 46, 37, 20, 27, 25],[24, 16, 12, 6],[23, 15, 8, 4]⟩
  else ⟨[65, 51, 45, 46, 37, 20, 27, 25],[23, 15, 8, 4],[24, 16, 12, 6]⟩

private def tNarrow21606672 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 197 ⟨623017,791511,0,824681⟩ (.tip 6 [(177,118),(213,183),(93,273)]) (.tip 6 [(270,118),(120,114)]) null (.tip 6 [(150,747),(186,183),(120,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(270,236),(120,170),(120,114)]) (.tip 6 [(150,236),(186,183),(120,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(270,758),(120,93)]) (.tip 6 [(150,758),(120,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(150,736),(120,94)]) (.cut 94 ⟨747351,0,0,679561⟩ (.tip 6 [(150,730),(120,94)]) null null (.tip 6 [(120,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803548,670863⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(270,717),(120,670)]) (.tip 6 [(270,79),(120,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(270,86),(120,75)]) (.tip 6 [(270,79),(120,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(270,89),(120,75)]) (.tip 6 [(270,706),(120,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(270,670),(120,74)]) null (.tip 6 [(120,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(270,145),(120,91),(120,8)]) (.tip 6 [(150,145),(120,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(150,166),(240,719),(120,94)]) (.tip 6 [(84,28),(306,719),(120,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(204,29),(186,719),(120,34)]) (.tip 6 [(150,29),(120,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(84,166),(306,719)]) (.tip 6 [(150,166),(120,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(150,30),(120,94)]) (.tip 6 [(120,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(150,736),(120,94)]) (.tip 6 [(120,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(150,30),(120,94)]) (.tip 6 [(84,32),(306,0),(120,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(204,30),(186,719),(120,34)]) (.tip 6 [(150,30),(120,94)]) null null) null) (.tip 6 [(306,719),(120,94)]) null) null))) null null (.cut 72 ⟨770005,0,726832,0⟩ (.tip 6 [(306,162),(36,94),(84,72)]) null (.tip 6 [(306,162),(120,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675270,754836,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(150,730),(120,94)]) (.tip 6 [(84,25),(306,731),(120,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(84,736),(306,756),(120,94)]) (.tip 6 [(150,730),(240,756),(120,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(270,730)]) (.tip 6 [(84,25),(306,731)])) (.tip 6 [(306,756)]) null)) null (.tip 6 [(84,736),(306,96),(120,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(84,736),(306,756),(120,94)]) (.tip 6 [(150,736),(120,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(150,736),(120,94)]) (.tip 6 [(150,736),(240,18),(120,94)]) null) null null (.tip 6 [(306,727),(120,94)])) (.tip 6 [(306,162),(120,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(306,162),(120,94)]) null null (.tip 6 [(270,162),(120,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(204,145),(186,744),(120,93)]) (.tip 6 [(186,744),(120,93)])) (.cut 77 ⟨0,732760,691426,0⟩ null (.tip 6 [(204,145),(186,77),(120,93)]) (.tip 6 [(204,84),(186,150),(120,93)]) null) null) (.cut 94 ⟨725687,0,0,701225⟩ (.tip 6 [(270,145),(120,9)]) null null (.tip 6 [(120,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(84,84),(306,752)]) (.tip 6 [(204,84),(186,705),(120,93)]) null null) null) null))

private theorem validNarrow21606672 : ProductTree.inspect HighTotal.rows
    ⟨20,51,65,45⟩ 129918797 ⟨800899,820199,833899,844599⟩ tNarrow21606672 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow21606672 : blockedThree 2 n j gNarrow21606672 :=
  rejectThree hij hj hbad hr 2 gNarrow21606672 Narrow21606672.sample wNarrow21606672 78001827 129918797
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow21606672)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow21606672.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
