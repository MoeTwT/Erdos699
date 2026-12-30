module

public import Erdos699.EightJetGapBase
public import Erdos699.EightJetRim62
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Restrictions on row seven from reflected sets of missing marks -/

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

def g62 (u : Bool) : Holes := if u then ({4},∅) else ({2},∅)

private def w62 (u : Bool) : Plan :=
  if u then ⟨[62,52,41,44,35,22,27,21],[25,19,13,8],[24,18,9,6]⟩
  else ⟨[62,52,41,44,35,22,27,21],[24,18,9,6],[25,19,13,8]⟩

private def t62 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.tip 6 [(153,118),(219,183),(93,273)]) (.tip 6 [(246,118),(132,114)]) null (.tip 6 [(114,747),(180,183),(132,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(246,236),(126,170),(132,114)]) (.tip 6 [(114,236),(180,183),(132,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(246,758),(132,93)]) (.tip 6 [(114,758),(132,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨730197,0,0,696716⟩ (.tip 6 [(114,730),(132,94)]) null null (.tip 6 [(114,730),(132,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.tip 6 [(246,726),(126,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(246,86),(126,75)]) (.tip 6 [(240,79),(132,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(246,89),(126,75)]) (.tip 6 [(240,706),(132,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(246,730),(126,74)]) null (.tip 6 [(132,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(246,145),(126,91),(132,8)]) (.tip 6 [(114,145),(132,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(246,166),(126,719),(132,34)]) (.tip 6 [(114,166),(132,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(192,28),(180,719),(132,34)]) (.tip 6 [(114,28),(132,94)]) null null)) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(192,29),(180,719),(132,34)]) (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(132,94)]) (.tip 6 [(132,94)])) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(312,719)]) (.tip 6 [(114,166),(132,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(114,30),(132,94)]) (.tip 6 [(132,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 736 ⟨0,0,734909,705130⟩ null null (.tip 6 [(114,33),(132,94)]) (.tip 6 [(114,736),(132,94)])) (.tip 6 [(132,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(114,30),(132,94)]) (.tip 6 [(60,32),(312,0),(132,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(180,719),(132,34)]) (.tip 6 [(192,31),(180,719),(132,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(132,94)]) (.tip 6 [(114,31),(132,94)])) null null) null) (.tip 6 [(312,719),(132,94)]) null) null))) null null (.cut 686 ⟨773745,0,721698,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(312,162)]) (.tip 6 [(240,0),(132,72)]) null null) null (.tip 6 [(312,719),(132,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,676191,753916,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(114,730),(132,94)]) (.tip 6 [(60,25),(312,731),(132,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(312,756),(132,94)]) (.tip 6 [(114,730),(258,756),(132,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(246,730)]) (.tip 6 [(60,26),(312,731)])) (.tip 6 [(312,756)]) null)) null (.tip 6 [(60,736),(312,96),(132,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(312,756),(132,94)]) (.tip 6 [(114,736),(132,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(114,736),(132,94)]) (.tip 6 [(114,736),(132,94)]) null) (.tip 6 [(114,672),(132,94)]) null) null null (.tip 6 [(312,727),(132,94)])) (.tip 6 [(312,162),(132,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨733361,0,0,685983⟩ (.tip 6 [(312,162),(132,94)]) null null (.tip 6 [(312,162),(132,94)])) null null (.cut 686 ⟨774095,0,721348,0⟩ (.tip 6 [(240,162),(132,72)]) null (.tip 6 [(240,719),(132,677)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(192,145),(180,744),(132,732)]) (.tip 6 [(246,145),(132,93)]) null null) (.tip 6 [(180,744),(132,93)])) (.cut 77 ⟨0,733213,690972,0⟩ null (.tip 6 [(192,145),(180,77),(132,93)]) (.tip 6 [(192,84),(180,150),(132,93)]) null) null) (.cut 94 ⟨730197,0,0,696716⟩ (.tip 6 [(114,145),(132,94)]) null null (.tip 6 [(132,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(312,752)]) (.tip 6 [(192,84),(180,705),(132,93)]) null null) null) null))

private theorem valid62 : ProductTree.inspect HighTotal.rows
    ⟨22,52,62,41⟩ 126958889 ⟨800899,820199,833899,844599⟩ t62 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed62 : blocked n j g62 :=
  reject hij hj hbad hr g62 Rim62.sample w62 55001827 126958889
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid62)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim62.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

include hij hj hbad hr in
theorem required_six : 2 ∈ strongMarks n j 6 ∧ 4 ∈ strongMarks n j 6 := by
  have h6 := strong_sub_grid hij hj hbad (by decide : 6 < 8)
  have h7 := strong_sub_grid hij hj hbad (by decide : 7 < 8)
  have aux (a : ℕ) (ha : a ∉ strongMarks n j 6) :
      allowed ({a}, ∅) (strongMarks n j 6) (strongMarks n j 7) := by
    constructor
    · change strongMarks n j 6 ⊆ range 7 \ {a}
      intro b hb
      exact mem_sdiff.mpr ⟨h6 hb, fun he => ha ((mem_singleton.mp he) ▸ hb)⟩
    · change strongMarks n j 7 ⊆ range 8 \ ∅
      simpa only [sdiff_empty] using h7
  exact ⟨Classical.byContradiction fun h => closed62 hij hj hbad hr false (aux 2 h),
    Classical.byContradiction fun h => closed62 hij hj hbad hr true (aux 4 h)⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
