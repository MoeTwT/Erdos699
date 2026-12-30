module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow2075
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

private def wNarrow2075 (u : Bool) : Plan :=
  if u then ⟨[50, 40, 36, 35, 28, 16, 20, 19],[18, 13, 4, 3],[18, 15, 11, 5]⟩
  else ⟨[50, 40, 36, 35, 28, 16, 20, 19],[18, 15, 11, 5],[18, 13, 4, 3]⟩

private def tNarrow2075 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584133,811213⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,573982,830483⟩ null null (.tip 6 [(120,233),(144,229),(96,273)]) (.tip 6 [(60,172),(240,183)])) (.tip 6 [(216,118),(96,114)]) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(120,746),(144,148),(96,207)]) (.tip 6 [(144,229),(96,207)]) null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.tip 6 [(216,236),(84,170),(96,114)]) (.tip 6 [(216,164),(84,170),(96,114)])) (.tip 6 [(120,236),(144,183),(96,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(216,758),(96,93)]) (.tip 6 [(120,758),(96,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(120,736),(96,94)]) (.tip 6 [(120,730),(96,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803318,671093⟩ null null (.tip 6 [(216,717),(84,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(204,86),(96,75)]) (.tip 6 [(204,79),(96,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(216,89),(84,75)]) (.tip 6 [(204,706),(96,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(204,670),(96,74)]) null (.tip 6 [(96,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(216,145),(84,91),(96,8)]) (.tip 6 [(120,145),(96,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(120,166),(180,719),(96,94)]) (.tip 6 [(60,28),(240,719),(96,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(156,29),(144,719),(96,34)]) (.tip 6 [(120,29),(96,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(240,719)]) (.tip 6 [(120,166),(96,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(120,30),(96,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(120,736),(96,94)]) (.tip 6 [(96,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(60,30),(240,0)]) (.tip 6 [(156,30),(144,719),(96,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(120,30),(96,94)]) (.tip 6 [(60,32),(240,0),(96,94)])) null null) (.tip 6 [(240,719),(96,94)]) null) null))) null null (.cut 72 ⟨770293,0,726544,0⟩ (.tip 6 [(240,162),(36,94),(60,72)]) null (.tip 6 [(240,162),(96,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(120,730),(96,94)]) (.tip 6 [(60,25),(240,731),(96,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(240,756),(96,94)]) (.tip 6 [(120,730),(180,756),(96,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(216,730),(84,731)]) (.tip 6 [(240,756)]) null)) null (.tip 6 [(60,736),(240,96),(96,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(240,756),(96,94)]) (.tip 6 [(120,736),(96,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(60,736),(240,727),(96,94)]) null null (.tip 6 [(240,727),(96,94)])) (.tip 6 [(240,162),(96,94)]) null) null) null) null (.cut 94 ⟨747257,0,0,679656⟩ (.tip 6 [(240,162),(96,94)]) null null (.tip 6 [(240,162),(36,94),(60,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(156,145),(144,744),(96,93)]) (.tip 6 [(144,744),(96,93)])) (.cut 77 ⟨0,732891,691294,0⟩ null (.tip 6 [(156,145),(144,77),(96,93)]) (.tip 6 [(156,84),(144,150),(96,93)]) null) null) (.cut 94 ⟨725686,0,0,701226⟩ (.tip 6 [(216,145),(96,9)]) null null (.tip 6 [(96,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(240,752)]) (.tip 6 [(156,84),(144,705),(96,93)]) null null) null) null))

private theorem validNarrow2075 : ProductTree.inspect HighTotal.rows
    ⟨16,40,50,36⟩ 101937559 ⟨800899,820199,833899,844599⟩ tNarrow2075 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow2075 : blockedThree 2 n j gNarrow2075 :=
  rejectThree hij hj hbad hr 2 gNarrow2075 Narrow2075.sample wNarrow2075 55001827 101937559
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow2075)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow2075.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
