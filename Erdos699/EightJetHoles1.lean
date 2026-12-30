module

public import Erdos699.EightJetGapBase
public import Erdos699.EightJetGap6162
public import Erdos699.EightJetGap6164
public import Erdos699.EightJetGap6264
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

def g6162 (u : Bool) : Holes := if u then ({4,5},∅) else ({1,2},∅)

private def w6162 (u : Bool) : Plan :=
  if u then ⟨[28,23,18,19,15,9,13,9],[12,9,6,4],[11,7,4,3]⟩
  else ⟨[28,23,18,19,15,9,13,9],[11,7,4,3],[12,9,6,4]⟩

private def t6162 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 208 ⟨624018,793336,0,823494⟩ (.tip 6 [(69,118),(99,183),(39,273)]) (.tip 6 [(108,118),(54,302)]) null (.tip 6 [(54,747),(84,183),(54,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(108,236),(60,170),(54,302)]) (.tip 6 [(54,236),(84,183),(54,207)]) null)) (.cut 93 ⟨706744,709957,0,0⟩ (.tip 6 [(108,758),(54,93)]) (.tip 6 [(54,758),(54,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(54,730),(54,94)]) null null (.tip 6 [(54,730),(54,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791846,676393⟩ null null (.tip 6 [(108,726),(60,670)]) (.tip 6 [(114,79),(54,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(108,86),(6,79),(54,75)]) (.tip 6 [(114,79),(54,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(108,89),(6,653),(54,75)]) (.tip 6 [(108,706),(6,79),(54,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(108,730),(6,670),(54,74)]) null (.tip 6 [(54,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(108,145),(60,91),(54,8)]) (.tip 6 [(54,145),(54,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(54,166),(114,719),(54,94)]) (.tip 6 [(30,28),(138,719),(54,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(84,29),(84,719),(54,34)]) (.tip 6 [(54,29),(54,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(30,166),(138,719)]) (.tip 6 [(54,166),(54,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(54,30),(54,94)]) (.tip 6 [(54,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(108,736)]) null null (.tip 6 [(54,94)])) (.tip 6 [(54,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(54,30),(54,94)]) (.tip 6 [(30,32),(138,0),(54,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(84,30),(84,719),(54,34)]) (.tip 6 [(54,30),(54,94)]) null null) null) (.tip 6 [(138,719),(54,94)]) null) null))) null null (.cut 72 ⟨770326,0,726511,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(138,162)]) (.tip 6 [(114,0),(54,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(138,162),(54,94)]) null null (.tip 6 [(138,162),(24,13),(30,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675903,754204,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(54,730),(54,94)]) (.tip 6 [(30,25),(138,731),(54,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(30,736),(138,756),(54,94)]) (.tip 6 [(54,730),(114,756),(54,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(108,730)]) (.tip 6 [(30,26),(138,731)])) (.tip 6 [(138,756)]) null)) null (.tip 6 [(30,736),(138,96),(54,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(30,736),(138,756),(54,94)]) (.tip 6 [(54,736),(54,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(114,19),(54,94)]) (.tip 6 [(54,672),(54,94)]) null) null null (.tip 6 [(138,727),(54,94)])) (.tip 6 [(138,162),(54,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 52 ⟨732125,0,0,686036⟩ (.tip 6 [(138,162),(54,94)]) null null (.tip 6 [(138,162),(54,94)])) null null (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(114,162),(54,72)]) null (.tip 6 [(114,719),(54,677)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(84,145),(84,744),(54,732)]) (.tip 6 [(108,145),(60,91),(54,93)]) null null) (.cut 77 ⟨0,733071,691114,0⟩ null (.tip 6 [(84,145),(84,77),(54,93)]) (.tip 6 [(84,84),(84,150),(54,93)]) null) null) (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(54,145),(54,94)]) null null (.tip 6 [(54,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(30,84),(138,752)]) (.tip 6 [(84,84),(84,705),(54,93)]) null null) null) null))

private theorem valid6162 : ProductTree.inspect HighTotal.rows
    ⟨9,23,28,18⟩ 55966721 ⟨800899,820199,833899,844599⟩ t6162 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed6162 : blocked n j g6162 :=
  reject hij hj hbad hr g6162 Gap6162.sample w6162 22001827 55966721
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid6162)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap6162.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g6164 (u : Bool) : Holes := if u then ({2,5},∅) else ({1,4},∅)

private def w6164 (u : Bool) : Plan :=
  if u then ⟨[38,32,26,27,22,14,18,13],[16,12,7,5],[16,11,9,5]⟩
  else ⟨[38,32,26,27,22,14,18,13],[16,11,9,5],[16,12,7,5]⟩

private def t6164 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.tip 6 [(96,118),(132,183),(60,273)]) (.tip 6 [(156,118),(84,114)]) null (.tip 6 [(72,747),(108,183),(84,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(156,236),(72,170),(84,114)]) (.tip 6 [(72,236),(108,183),(84,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(156,758),(84,93)]) (.tip 6 [(72,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨730283,0,0,696629⟩ (.tip 6 [(72,730),(84,94)]) null null (.tip 6 [(72,730),(84,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(156,726),(72,670)]) (.tip 6 [(156,86),(72,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(156,89),(72,75)]) (.tip 6 [(156,706),(72,75)]) null)) null (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(156,730),(72,74)]) null (.tip 6 [(84,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(156,145),(72,91),(84,8)]) (.tip 6 [(72,145),(84,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(72,166),(156,719),(84,94)]) (.tip 6 [(36,28),(192,719),(84,94)])) (.tip 6 [(36,29),(192,719),(84,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(36,166),(192,719)]) (.tip 6 [(72,166),(84,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 33 ⟨0,0,733500,713114⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(72,30),(84,94)]) (.tip 6 [(36,5),(192,17),(84,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(156,736),(72,17)]) null null (.tip 6 [(192,17),(84,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(120,30),(108,0),(84,34)]) (.tip 6 [(36,30),(192,0),(84,94)]) null null) (.tip 6 [(192,719),(84,94)]) null) null))) null null (.cut 686 ⟨773745,0,721698,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(192,162)]) (.tip 6 [(144,0),(84,72)]) null null) null (.tip 6 [(192,719),(84,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,676247,753859,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(72,730),(84,94)]) (.tip 6 [(36,25),(192,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(72,730),(156,756),(84,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(156,730),(72,731)]) (.tip 6 [(192,756)]) null)) null (.tip 6 [(36,736),(192,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(36,736),(192,756),(84,94)]) null null (.tip 6 [(192,756),(84,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(36,736),(192,727),(84,94)]) null null (.tip 6 [(192,727),(84,94)])) (.tip 6 [(192,162),(84,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨733400,0,0,685944⟩ (.tip 6 [(192,162),(84,94)]) null null (.tip 6 [(192,162),(84,94)])) null null (.cut 686 ⟨774361,0,721082,0⟩ (.tip 6 [(144,162),(84,72)]) null (.tip 6 [(144,719),(84,677)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(120,145),(108,744),(84,732)]) (.tip 6 [(156,145),(72,91),(84,93)]) null null) (.cut 77 ⟨0,733240,690945,0⟩ null (.tip 6 [(120,145),(108,77),(84,93)]) (.tip 6 [(120,84),(108,150),(84,93)]) null) null) (.cut 94 ⟨730283,0,0,696629⟩ (.tip 6 [(72,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(36,84),(192,752)]) (.tip 6 [(120,84),(108,705),(84,93)]) null null) null) null))

private theorem valid6164 : ProductTree.inspect HighTotal.rows
    ⟨14,32,38,26⟩ 78960111 ⟨800899,820199,833899,844599⟩ t6164 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed6164 : blocked n j g6164 :=
  reject hij hj hbad hr g6164 Gap6164.sample w6164 30001827 78960111
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid6164)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap6164.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g6264 (u : Bool) : Holes := if u then ({2,4},∅) else ({2,4},∅)

private def w6264 (u : Bool) : Plan :=
  if u then ⟨[43,37,30,29,23,16,20,12],[19,14,9,6],[19,15,9,7]⟩
  else ⟨[43,37,30,29,23,16,20,12],[19,15,9,7],[19,14,9,6]⟩

private def t6264 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574353,830112⟩ null null (.tip 6 [(84,233),(126,229),(96,273)]) (.tip 6 [(84,758),(126,183),(96,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(180,236),(78,170),(96,302)]) (.tip 6 [(84,236),(126,183),(96,207)]) null)) (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(180,758),(96,93)]) (.tip 6 [(84,758),(96,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 94 ⟨730046,0,0,696866⟩ (.tip 6 [(180,730),(78,47)]) null null (.tip 6 [(84,730),(96,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.tip 6 [(180,717),(78,75)]) (.tip 6 [(180,89),(78,75)])) null (.tip 6 [(162,670),(96,72)]) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.tip 6 [(36,145),(222,719),(96,94)]) (.tip 6 [(36,736),(222,162),(96,94)])) null null (.cut 72 ⟨770767,0,726070,0⟩ (.tip 6 [(222,162),(60,94),(36,72)]) null (.tip 6 [(222,162),(96,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,676546,753560,0⟩ null (.tip 6 [(84,730),(174,731),(96,94)]) (.tip 6 [(36,736),(222,727),(96,94)]) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(222,162),(96,94)]) null null (.tip 6 [(162,162),(96,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(132,145),(126,744),(96,93)]) (.tip 6 [(132,84),(126,150),(96,93)]) null) (.cut 94 ⟨730046,0,0,696866⟩ (.tip 6 [(84,145),(96,94)]) null null (.tip 6 [(96,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(36,84),(222,752)]) (.tip 6 [(132,84),(126,705),(96,93)]) null null) null) null))

private theorem valid6264 : ProductTree.inspect HighTotal.rows
    ⟨16,37,43,30⟩ 90951877 ⟨800899,820199,833899,844599⟩ t6264 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed6264 : blocked n j g6264 :=
  reject hij hj hbad hr g6264 Gap6264.sample w6264 21001827 90951877
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid6264)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap6264.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
