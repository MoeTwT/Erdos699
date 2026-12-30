module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim62707176
public import Erdos699.EightJetRim717276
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

def g62707176 (u : Bool) : Holes := if u then ({4},{1,6,7}) else ({2},{0,1,6})

private def w62707176 (u : Bool) : Plan :=
  if u then ⟨[35,28,22,25,20,11,16,14],[14,10,7,4],[12,8,4,3]⟩
  else ⟨[35,28,22,25,20,11,16,14],[12,8,4,3],[14,10,7,4]⟩

private def t62707176 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574968,829497⟩ null null (.tip 6 [(66,233),(102,183),(66,273)]) (.tip 6 [(66,758),(102,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(132,236),(78,170),(66,302)]) (.tip 6 [(66,236),(102,183),(66,207)]) null)) (.tip 6 [(132,758),(66,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,730),(66,94)]) null null (.tip 6 [(66,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791983,676256⟩ null null (.tip 6 [(132,726),(78,670)]) (.tip 6 [(144,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(132,86),(12,79),(66,75)]) (.tip 6 [(144,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(132,89),(12,653),(66,75)]) (.tip 6 [(132,706),(12,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(132,730),(12,670),(66,74)]) null (.tip 6 [(66,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(144,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(168,719)]) (.tip 6 [(66,166),(66,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,32),(66,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(132,736),(78,17)]) null null (.tip 6 [(168,17),(66,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(168,719),(66,94)]) (.tip 6 [(42,4),(168,719),(66,94)])) (.tip 6 [(42,31),(168,0),(66,94)])) (.tip 6 [(168,719),(66,94)]) null) null)) null null (.cut 72 ⟨770160,0,726677,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(168,162)]) (.tip 6 [(144,0),(66,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(168,162),(24,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(66,94)]) (.tip 6 [(42,25),(168,731),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,730),(144,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(42,25),(168,731)])) (.tip 6 [(168,756)]) null)) null (.tip 6 [(42,736),(168,96),(66,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,736),(66,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(168,727),(66,94)]) null null (.tip 6 [(168,727),(66,94)])) (.tip 6 [(168,162),(66,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(144,162),(66,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(108,145),(102,744),(66,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(168,150)]) (.tip 6 [(108,145),(102,77),(66,93)]) null null) null) (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(168,752)]) (.tip 6 [(108,84),(102,705),(66,93)]) null null) null) null))

private theorem valid62707176 : ProductTree.inspect HighTotal.rows
    ⟨11,28,35,22⟩ 68948339 ⟨800899,820199,833899,844599⟩ t62707176 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed62707176 : blocked n j g62707176 :=
  reject hij hj hbad hr g62707176 Rim62707176.sample w62707176 40001827 68948339
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid62707176)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim62707176.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g717276 (u : Bool) : Holes := if u then (∅,{1,5,6}) else (∅,{1,2,6})

private def w717276 (u : Bool) : Plan :=
  if u then ⟨[38,29,22,27,21,11,15,17],[14,9,7,4],[13,8,4,3]⟩
  else ⟨[38,29,22,27,21,11,15,17],[13,8,4,3],[14,9,7,4]⟩

private def t717276 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 236 ⟨0,0,588292,810262⟩ null null (.tip 6 [(93,758),(135,183),(39,273)]) (.tip 6 [(93,236),(135,183),(39,207)])) (.tip 6 [(132,758),(66,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(66,736),(66,94)]) (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(66,730),(66,94)]) null (.tip 6 [(66,736),(66,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(132,717),(96,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(132,86),(30,79),(66,75)]) (.tip 6 [(132,88),(30,79),(66,75)])) (.tip 6 [(162,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨695906,0,826847,0⟩ (.tip 6 [(132,89),(96,653)]) null (.tip 6 [(132,706),(30,78),(66,75)]) null) (.tip 6 [(132,706),(30,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(162,670),(66,74)]) null (.tip 6 [(66,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(162,91),(66,94)]) (.tip 6 [(54,166),(174,719),(66,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,736),(162,17),(66,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(54,4),(174,162)]) (.tip 6 [(54,4),(174,0),(66,94)]) null null) null)) null null (.cut 72 ⟨769569,0,727269,0⟩ (.tip 6 [(174,162),(66,94)]) null (.tip 6 [(174,162),(66,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 731 ⟨0,661933,771838,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(66,94)]) (.tip 6 [(54,25),(174,731),(66,94)])) (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(66,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(54,25),(174,731)])) null (.tip 6 [(66,94)]) null)) null) (.cut 730 ⟨0,0,760523,697492⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(66,730),(162,756),(66,94)]) (.tip 6 [(54,736),(174,756),(66,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(66,730),(162,756),(66,94)]) (.tip 6 [(174,756),(66,94)]) null)) null) null (.cut 94 ⟨749244,0,0,677669⟩ (.tip 6 [(66,736),(66,94)]) null null (.tip 6 [(66,72)])) null) (.cut 94 ⟨749244,0,0,677669⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(174,727),(66,94)]) (.tip 6 [(54,672),(174,162),(66,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(174,727),(66,94)]) null (.tip 6 [(162,162),(66,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(120,145),(108,744),(66,93)]) (.tip 6 [(120,145),(108,150),(66,93)]) null) (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(66,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.tip 6 [(54,84),(174,752),(66,94)]) null) null))

private theorem valid717276 : ProductTree.inspect HighTotal.rows
    ⟨11,29,38,22⟩ 71936249 ⟨800899,820199,833899,844599⟩ t717276 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed717276 : blocked n j g717276 :=
  reject hij hj hbad hr g717276 Rim717276.sample w717276 46001827 71936249
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid717276)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim717276.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
