module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetFill40
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The site (4,0) and its reflection are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null10 : ProductTree.Branch := .tip 1 []

private def tree10 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null10 null10 (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null10 null10 (.cut 217 ⟨624866,794550,0,820949⟩ (.tip 6 [(186,118),(252,183),(108,273)]) (.tip 6 [(294,118),(162,114)]) null10 (.tip 6 [(132,747),(198,183),(162,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null10 (.tip 6 [(294,236),(144,170),(162,114)]) (.tip 6 [(132,236),(198,183),(162,207)]) null10)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(294,758),(162,93)]) (.tip 6 [(132,758),(162,94)]) null10 null10) null10 null10) (.cut 92 ⟨0,706556,713853,0⟩ null10 (.cut 670 ⟨0,646568,779383,0⟩ null10 (.cut 23 ⟨0,0,762000,692025⟩ null10 null10 (.cut 94 ⟨730855,0,0,696058⟩ (.tip 6 [(132,730),(162,94)]) null10 null10 (.tip 6 [(132,730),(162,94)])) (.cut 74 ⟨724872,0,774907,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null10 null10 (.cut 86 ⟨0,0,801895,672516⟩ null10 null10 (.cut 717 ⟨0,0,791581,676658⟩ null10 null10 (.tip 6 [(294,726),(144,61)]) (.tip 6 [(276,79),(162,75)])) (.cut 76 ⟨706805,0,806773,0⟩ (.tip 6 [(294,86),(144,79)]) null10 (.tip 6 [(276,86),(162,75)]) null10)) (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(294,89),(144,653)]) null10 (.tip 6 [(276,706),(162,75)]) null10)) null10 (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(132,730),(162,94)]) null10 (.tip 6 [(162,94)]) null10) null10)) (.cut 672 ⟨0,0,736338,703497⟩ null10 null10 (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null10 null10 (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(294,145),(144,91),(162,8)]) (.tip 6 [(132,145),(162,94)]) null10 null10) (.cut 4 ⟨0,0,728000,716957⟩ null10 null10 (.cut 719 ⟨0,701050,722469,0⟩ null10 (.cut 3 ⟨0,0,725500,719662⟩ null10 null10 (.cut 2 ⟨0,0,724000,721749⟩ null10 null10 (.cut 94 ⟨724901,0,0,702011⟩ (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(294,166),(144,719),(162,34)]) (.tip 6 [(294,166),(162,9)]) null10 null10) null10 null10 (.tip 6 [(360,719),(162,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(240,28),(198,719),(162,34)]) (.tip 6 [(132,28),(162,94)]) null10 null10)) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(240,29),(198,719),(162,34)]) (.cut 29 ⟨0,0,727500,717437⟩ null10 null10 (.tip 6 [(162,94)]) (.tip 6 [(162,94)])) null10 null10)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(78,166),(360,719)]) (.tip 6 [(132,166),(162,94)]) null10 null10) null10) (.cut 16 ⟨0,697367,731000,0⟩ null10 (.cut 5 ⟨0,0,732500,713648⟩ null10 null10 (.cut 32 ⟨0,0,730500,714919⟩ null10 null10 (.tip 6 [(132,30),(162,94)]) (.tip 6 [(162,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null10 (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(294,736)]) null10 null10 (.tip 6 [(162,94)])) (.tip 6 [(162,94)]) null10)) (.cut 719 ⟨0,701050,722469,0⟩ null10 (.cut 15 ⟨0,698935,730000,0⟩ null10 (.cut 31 ⟨0,0,729500,715668⟩ null10 null10 (.tip 6 [(132,30),(162,94)]) (.tip 6 [(78,32),(360,0),(162,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null10 null10 (.tip 6 [(198,719),(162,34)]) (.tip 6 [(240,31),(198,719),(162,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null10 null10 (.tip 6 [(162,94)]) (.tip 6 [(132,31),(162,94)])) null10 null10) null10) (.tip 6 [(360,719),(162,94)]) null10) null10))) null10 null10 (.cut 686 ⟨773745,0,721698,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(360,162)]) (.tip 6 [(276,0),(162,72)]) null10 null10) null10 (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(360,719),(162,94)]) null10 null10 (.tip 6 [(276,719),(162,677)])) null10)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675911,754195,0⟩ null10 (.cut 731 ⟨0,662514,771257,0⟩ null10 (.cut 24 ⟨0,0,768500,686663⟩ null10 null10 (.tip 6 [(132,730),(162,94)]) (.tip 6 [(78,25),(360,731),(162,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null10 null10 (.cut 730 ⟨0,0,759722,698293⟩ null10 null10 (.tip 6 [(78,736),(360,756),(162,94)]) (.tip 6 [(132,730),(306,756),(162,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null10 (.cut 25 ⟨0,0,770000,685737⟩ null10 null10 (.tip 6 [(294,730)]) (.tip 6 [(78,26),(360,731)])) (.tip 6 [(360,756)]) null10)) null10 (.tip 6 [(78,736),(360,96),(162,94)]) null10) null10) (.cut 20 ⟨0,684288,745500,0⟩ null10 (.cut 21 ⟨0,680058,748500,0⟩ null10 (.tip 6 [(78,736),(360,756),(162,94)]) (.tip 6 [(132,736),(162,94)]) null10) (.cut 17 ⟨0,695395,732500,0⟩ null10 (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null10 (.cut 19 ⟨0,688280,742500,0⟩ null10 (.tip 6 [(132,736),(162,94)]) (.tip 6 [(132,736),(162,94)]) null10) (.tip 6 [(132,672),(162,94)]) null10) null10 null10 (.tip 6 [(360,727),(162,94)])) (.tip 6 [(360,162),(162,94)]) null10) null10) null10) null10 (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨733665,0,0,685680⟩ (.tip 6 [(360,162),(162,94)]) null10 null10 (.tip 6 [(360,162),(162,94)])) null10 null10 (.cut 686 ⟨774389,0,721054,0⟩ (.tip 6 [(276,162),(162,72)]) null10 (.tip 6 [(276,719),(162,677)]) null10)) null10)) null10) (.cut 705 ⟨0,748165,628844,0⟩ null10 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null10 (.cut 1 ⟨0,0,711500,725286⟩ null10 null10 (.tip 6 [(240,145),(198,744),(162,93)]) (.tip 6 [(198,744),(162,93)])) (.cut 77 ⟨0,733075,691110,0⟩ null10 (.tip 6 [(240,145),(198,77),(162,93)]) (.tip 6 [(240,84),(198,150),(162,93)]) null10) null10) (.cut 94 ⟨730855,0,0,696058⟩ (.tip 6 [(132,145),(162,94)]) null10 null10 (.tip 6 [(162,94)])) null10 null10) (.cut 491 ⟨664000,754465,0,0⟩ (.tip 6 [(78,84),(360,752)]) (.tip 6 [(240,84),(198,705),(162,93)]) null10 null10) null10) null10))

private def plan10 (u : Bool) : Plan :=
  if u then ⟨[73, 60, 49, 54, 48, 27, 31, 26],[30, 23, 17, 10],[25, 21, 15, 8]⟩
  else ⟨[73, 60, 49, 54, 48, 27, 31, 26],[25, 21, 15, 8],[30, 23, 17, 10]⟩

private theorem valid10 : ProductTree.inspect HighTotal.rows
    ⟨27,60,73,49⟩ 149948195 ⟨800899,820199,833899,844599⟩ tree10 = true := by
  decide +kernel

theorem pair40 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    0 ∈ strongMarks n j 4 ∧ 4 ∈ strongMarks n j 4 := by
  have h := force_pair hij hj hbad hr (fun u => (4,if u then 4 else 0))
    (fun u => (4,if u then 4 else 0)) Fill40.sample plan10 69001827 149948195
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid10)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Fill40.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))
  exact ⟨(h false).elim id id, (h true).elim id id⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
