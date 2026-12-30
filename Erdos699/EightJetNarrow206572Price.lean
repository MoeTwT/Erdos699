module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206572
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

private def wNarrow206572 (u : Bool) : Plan :=
  if u then ⟨[50, 40, 35, 36, 29, 17, 22, 19],[19, 13, 8, 5],[17, 14, 8, 5]⟩
  else ⟨[50, 40, 35, 36, 29, 17, 22, 19],[17, 14, 8, 5],[19, 13, 8, 5]⟩

private def tNarrow206572 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 208 ⟨624045,793336,0,823466⟩ (.tip 6 [(135,118),(165,183),(75,273)]) (.tip 6 [(210,118),(102,114)]) null (.tip 6 [(108,747),(138,183),(102,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(210,236),(90,170),(102,114)]) (.tip 6 [(108,236),(138,183),(102,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(210,758),(102,93)]) (.tip 6 [(108,758),(102,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(108,736),(102,94)]) (.tip 6 [(108,730),(102,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.tip 6 [(210,726),(90,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(210,86),(90,75)]) (.tip 6 [(198,79),(102,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(210,89),(90,75)]) (.tip 6 [(198,706),(102,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(210,730),(90,74)]) null (.tip 6 [(102,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(210,145),(90,91),(102,8)]) (.tip 6 [(108,145),(102,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(108,166),(192,719),(102,94)]) (.tip 6 [(60,28),(240,719),(102,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(162,29),(138,719),(102,34)]) (.tip 6 [(108,29),(102,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(240,719)]) (.tip 6 [(108,166),(102,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(108,30),(102,94)]) (.tip 6 [(102,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(108,736),(102,94)]) (.tip 6 [(102,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(60,30),(240,0)]) (.tip 6 [(162,30),(138,719),(102,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(108,30),(102,94)]) (.tip 6 [(60,32),(240,0),(102,94)])) null null) (.tip 6 [(240,719),(102,94)]) null) null))) null null (.cut 72 ⟨770750,0,726087,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(240,162),(102,94)]) null null (.tip 6 [(198,162),(102,72)])) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(240,162),(102,94)]) null null (.tip 6 [(240,162),(42,13),(60,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(108,730),(102,94)]) (.tip 6 [(60,25),(240,731),(102,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(240,756),(102,94)]) (.tip 6 [(108,730),(192,756),(102,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(210,730),(90,731)]) (.tip 6 [(240,756)]) null)) null (.tip 6 [(60,736),(240,96),(102,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(240,756),(102,94)]) (.tip 6 [(108,736),(102,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(60,736),(240,727),(102,94)]) null null (.tip 6 [(240,727),(102,94)])) (.tip 6 [(240,162),(102,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(240,162),(102,94)]) null null (.tip 6 [(198,162),(102,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(162,145),(138,744),(102,732)]) (.tip 6 [(210,145),(90,91),(102,93)]) null null) (.cut 77 ⟨0,732891,691294,0⟩ null (.tip 6 [(162,145),(138,77),(102,93)]) (.tip 6 [(162,84),(138,150),(102,93)]) null) null) (.cut 94 ⟨727776,0,0,699137⟩ (.tip 6 [(108,145),(102,94)]) null null (.tip 6 [(102,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(240,752)]) (.tip 6 [(162,84),(138,705),(102,93)]) null null) null) null))

private theorem validNarrow206572 : ProductTree.inspect HighTotal.rows
    ⟨17,40,50,35⟩ 101935515 ⟨800899,820199,833899,844599⟩ tNarrow206572 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206572 : blockedThree 2 n j gNarrow206572 :=
  rejectThree hij hj hbad hr 2 gNarrow206572 Narrow206572.sample wNarrow206572 57001827 101935515
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206572)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206572.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
