module

public import Erdos699.EightJetGapBase
public import Erdos699.EightJetGap606166707677
public import Erdos699.EightJetGap60616672
public import Erdos699.EightJetGap60616675
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Exclusions from weak positions on rows six and seven -/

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

def g606166707677 (u : Bool) : Holes := if u then ({0,5,6},{0,1,7}) else ({0,1,6},{0,6,7})

private def w606166707677 (u : Bool) : Plan :=
  if u then ⟨[14,11,8,13,11,3,12,10],[2,1,1,0],[2,1,1,0]⟩
  else ⟨[14,11,8,13,11,3,12,10],[2,1,1,0],[2,1,1,0]⟩

private def t606166707677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(33,118),(51,183),(15,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(48,236),(36,170),(18,482)]) (.tip 6 [(30,236),(48,183),(18,207)]) null)) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(48,758),(18,93)]) (.tip 6 [(48,758),(18,93)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(30,736),(18,94)]) (.tip 6 [(30,730),(18,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(48,717),(36,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(48,86),(18,79),(18,75)]) (.tip 6 [(48,88),(18,79),(18,75)])) (.tip 6 [(66,79),(18,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(48,89),(36,653)]) null (.tip 6 [(48,706),(18,78),(18,75)]) null) (.tip 6 [(48,706),(18,79),(18,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(66,670),(18,74)]) null (.tip 6 [(18,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(30,145),(54,91),(18,94)]) (.tip 6 [(18,166),(66,719),(18,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(30,4),(18,94)]) (.tip 6 [(30,736),(54,17),(18,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(18,4),(66,0),(18,94)]) (.tip 6 [(66,719),(18,94)]) null) null)) null null (.cut 72 ⟨767628,0,729209,0⟩ (.tip 6 [(66,162),(18,94)]) null (.tip 6 [(66,162),(18,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(30,730),(18,94)]) (.tip 6 [(30,730),(18,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 731 ⟨0,662058,771713,0⟩ null (.tip 6 [(66,731),(18,74)]) (.tip 6 [(18,25),(66,731)]) null) null (.tip 6 [(18,94)]) null)) (.cut 730 ⟨0,0,760552,697463⟩ null null (.tip 6 [(18,730),(66,756),(18,94)]) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(30,730),(54,756),(18,94)]) (.tip 6 [(66,756),(18,94)]) null)) null) null (.tip 6 [(30,736),(18,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(18,736),(66,727),(18,94)]) (.tip 6 [(18,672),(66,162),(18,94)]) null) null (.cut 94 ⟨744548,0,0,682365⟩ (.tip 6 [(66,162),(18,94)]) null null (.tip 6 [(66,162),(18,94)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(36,145),(48,744),(18,93)]) (.cut 77 ⟨0,732769,691416,0⟩ null (.tip 6 [(36,145),(48,77),(18,93)]) (.tip 6 [(36,84),(48,150),(18,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(48,145),(18,9)]) null null (.tip 6 [(18,94)])) null null) (.tip 6 [(18,84),(66,752),(18,94)]) null) null))

private theorem valid606166707677 : ProductTree.inspect HighTotal.rows
    ⟨3,11,14,8⟩ 25885337 ⟨800899,820199,833899,844599⟩ t606166707677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606166707677 : blocked n j g606166707677 :=
  reject hij hj hbad hr g606166707677 Gap606166707677.sample w606166707677 48001827 25885337
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606166707677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606166707677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g60616672 (u : Bool) : Holes := if u then ({0,5,6},{5}) else ({0,1,6},{2})

private def w60616672 (u : Bool) : Plan :=
  if u then ⟨[35,28,22,26,21,11,18,14],[13,10,7,4],[11,8,4,2]⟩
  else ⟨[35,28,22,26,21,11,18,14],[11,8,4,2],[13,10,7,4]⟩

private def t60616672 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574968,829497⟩ null null (.tip 6 [(66,233),(102,183),(66,273)]) (.tip 6 [(66,758),(102,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(132,236),(78,170),(66,302)]) (.tip 6 [(66,236),(102,183),(66,207)]) null)) (.tip 6 [(132,758),(66,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,730),(66,94)]) null null (.tip 6 [(66,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791983,676256⟩ null null (.tip 6 [(132,726),(78,670)]) (.tip 6 [(144,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(132,86),(12,79),(66,75)]) (.tip 6 [(144,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(132,89),(12,653),(66,75)]) (.tip 6 [(132,706),(12,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(132,730),(12,670),(66,74)]) null (.tip 6 [(66,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(144,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(168,719)]) (.tip 6 [(66,166),(66,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,32),(66,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(66,736),(66,94)]) (.tip 6 [(66,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(168,719),(66,94)]) (.tip 6 [(42,4),(168,719),(66,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(108,31),(102,0),(66,34)]) (.tip 6 [(42,31),(168,0),(66,94)]) null null)) (.tip 6 [(168,719),(66,94)]) null) null)) null null (.cut 72 ⟨770160,0,726677,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(168,162)]) (.tip 6 [(144,0),(66,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(168,162),(24,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(66,94)]) (.tip 6 [(42,25),(168,731),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,730),(144,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(42,26),(168,731)])) (.tip 6 [(168,756)]) null)) null (.tip 6 [(42,736),(168,96),(66,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,736),(66,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(66,736),(144,19),(66,94)]) (.tip 6 [(66,672),(66,94)]) null) null null (.tip 6 [(168,727),(66,94)])) (.tip 6 [(168,162),(66,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(144,162),(66,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(108,145),(102,744),(66,732)]) (.tip 6 [(132,145),(78,91),(66,93)]) null null) (.cut 77 ⟨0,732891,691294,0⟩ null (.tip 6 [(108,145),(102,77),(66,93)]) (.tip 6 [(108,84),(102,150),(66,93)]) null) null) (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(168,752)]) (.tip 6 [(108,84),(102,705),(66,93)]) null null) null) null))

private theorem valid60616672 : ProductTree.inspect HighTotal.rows
    ⟨11,28,35,22⟩ 68932305 ⟨800899,820199,833899,844599⟩ t60616672 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed60616672 : blocked n j g60616672 :=
  reject hij hj hbad hr g60616672 Gap60616672.sample w60616672 47001827 68932305
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid60616672)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap60616672.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g60616675 (u : Bool) : Holes := if u then ({0,5,6},{2}) else ({0,1,6},{5})

private def w60616675 (u : Bool) : Plan :=
  if u then ⟨[37,30,24,28,22,12,19,15],[13,10,5,3],[13,9,7,4]⟩
  else ⟨[37,30,24,28,22,12,19,15],[13,9,7,4],[13,10,5,3]⟩

private def t60616675 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574784,829681⟩ null null (.tip 6 [(72,233),(108,183),(72,273)]) (.tip 6 [(72,758),(108,183),(72,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(144,236),(78,170),(72,302)]) (.tip 6 [(72,236),(108,183),(72,207)]) null)) (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(144,758),(72,93)]) (.tip 6 [(72,758),(72,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(72,730),(72,94)]) null null (.tip 6 [(72,730),(72,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791791,676448⟩ null null (.tip 6 [(144,726),(78,670)]) (.tip 6 [(150,79),(72,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(144,86),(6,79),(72,75)]) (.tip 6 [(150,79),(72,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(144,89),(6,653),(72,75)]) (.tip 6 [(144,706),(6,79),(72,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(144,730),(6,670),(72,74)]) null (.tip 6 [(72,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(144,145),(78,91),(72,8)]) (.tip 6 [(72,145),(72,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(72,166),(150,719),(72,94)]) (.tip 6 [(42,28),(180,719),(72,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(114,29),(108,719),(72,34)]) (.tip 6 [(72,29),(72,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(180,719)]) (.tip 6 [(72,166),(72,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(72,30),(72,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(72,736),(72,94)]) (.tip 6 [(72,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(42,30),(180,0)]) (.tip 6 [(114,30),(108,719),(72,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(72,30),(72,94)]) (.tip 6 [(42,32),(180,0),(72,94)])) null null) (.tip 6 [(180,719),(72,94)]) null) null))) null null (.cut 72 ⟨770393,0,726444,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(180,162)]) (.tip 6 [(150,0),(72,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(180,162),(72,94)]) null null (.tip 6 [(180,162),(30,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675723,754383,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(72,730),(72,94)]) (.tip 6 [(42,25),(180,731),(72,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(180,756),(72,94)]) (.tip 6 [(72,730),(150,756),(72,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(144,730)]) (.tip 6 [(42,25),(180,731)])) (.tip 6 [(180,756)]) null)) null (.tip 6 [(42,736),(180,96),(72,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(180,756),(72,94)]) (.tip 6 [(72,736),(72,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(72,736),(150,19),(72,94)]) (.tip 6 [(72,672),(72,94)]) null) null null (.tip 6 [(180,727),(72,94)])) (.tip 6 [(180,162),(72,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 52 ⟨732125,0,0,686036⟩ (.tip 6 [(180,162),(72,94)]) null null (.tip 6 [(180,162),(72,94)])) null null (.tip 6 [(150,162),(72,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(114,145),(108,744),(72,732)]) (.tip 6 [(144,145),(78,91),(72,93)]) null null) (.cut 77 ⟨0,732982,691203,0⟩ null (.tip 6 [(114,145),(108,77),(72,93)]) (.tip 6 [(114,84),(108,150),(72,93)]) null) null) (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(72,145),(72,94)]) null null (.tip 6 [(72,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(180,752)]) (.tip 6 [(114,84),(108,705),(72,93)]) null null) null) null))

private theorem valid60616675 : ProductTree.inspect HighTotal.rows
    ⟨12,30,37,24⟩ 73932175 ⟨800899,820199,833899,844599⟩ t60616675 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed60616675 : blocked n j g60616675 :=
  reject hij hj hbad hr g60616675 Gap60616675.sample w60616675 49001827 73932175
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid60616675)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap60616675.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
