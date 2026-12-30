module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow20606576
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

private def wNarrow20606576 (u : Bool) : Plan :=
  if u then ⟨[48, 38, 34, 35, 28, 15, 23, 18],[18, 10, 7, 3],[15, 13, 9, 4]⟩
  else ⟨[48, 38, 34, 35, 28, 15, 23, 18],[15, 13, 9, 4],[18, 10, 7, 3]⟩

private def tNarrow20606576 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584361,810985⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,574204,830261⟩ null null (.tip 6 [(114,233),(138,229),(90,273)]) (.tip 6 [(60,758),(228,183)])) (.tip 6 [(204,118),(90,114)]) null (.tip 6 [(114,746),(138,183),(90,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(204,236),(84,170),(90,114)]) (.tip 6 [(114,236),(138,183),(90,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(204,758),(90,93)]) (.tip 6 [(114,758),(90,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(114,736),(90,94)]) (.cut 94 ⟨747230,0,0,679682⟩ (.tip 6 [(114,730),(90,94)]) null null (.tip 6 [(90,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803414,670997⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(204,717),(84,670)]) (.tip 6 [(198,79),(90,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(198,86),(90,75)]) (.tip 6 [(198,79),(90,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(204,89),(84,75)]) (.tip 6 [(198,706),(90,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(198,670),(90,74)]) null (.tip 6 [(90,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(204,145),(84,91),(90,8)]) (.tip 6 [(114,145),(90,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(114,166),(174,719),(90,94)]) (.tip 6 [(60,28),(228,719),(90,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(150,29),(138,719),(90,34)]) (.tip 6 [(114,29),(90,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(228,719)]) (.tip 6 [(114,166),(90,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(114,30),(90,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(114,736),(90,94)]) (.tip 6 [(90,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(60,30),(228,0)]) (.tip 6 [(150,30),(138,719),(90,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(114,30),(90,94)]) (.tip 6 [(60,32),(228,0),(90,94)])) null null) (.tip 6 [(228,719),(90,94)]) null) null))) null null (.cut 72 ⟨770118,0,726719,0⟩ (.tip 6 [(228,162),(30,94),(60,72)]) null (.tip 6 [(228,162),(90,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675394,754712,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(114,730),(90,94)]) (.tip 6 [(60,25),(228,731),(90,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(228,756),(90,94)]) (.tip 6 [(114,730),(174,756),(90,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(204,730),(84,731)]) (.tip 6 [(228,756)]) null)) null (.tip 6 [(60,736),(228,96),(90,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(228,756),(90,94)]) (.tip 6 [(114,736),(90,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(60,736),(228,727),(90,94)]) null null (.tip 6 [(228,727),(90,94)])) (.tip 6 [(228,162),(90,94)]) null) null) null) null (.cut 94 ⟨747136,0,0,679778⟩ (.tip 6 [(228,162),(90,94)]) null null (.tip 6 [(228,162),(30,94),(60,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(150,145),(138,744),(90,93)]) (.tip 6 [(138,744),(90,93)])) (.cut 77 ⟨0,732820,691365,0⟩ null (.tip 6 [(150,145),(138,77),(90,93)]) (.tip 6 [(150,84),(138,150),(90,93)]) null) null) (.cut 94 ⟨725516,0,0,701396⟩ (.tip 6 [(204,145),(90,9)]) null null (.tip 6 [(90,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(228,752)]) (.tip 6 [(150,84),(138,705),(90,93)]) null null) null) null))

private theorem validNarrow20606576 : ProductTree.inspect HighTotal.rows
    ⟨15,38,48,34⟩ 96913625 ⟨800899,820199,833899,844599⟩ tNarrow20606576 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow20606576 : blockedThree 2 n j gNarrow20606576 :=
  rejectThree hij hj hbad hr 2 gNarrow20606576 Narrow20606576.sample wNarrow20606576 63001827 96913625
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow20606576)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow20606576.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
