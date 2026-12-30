module

public import Erdos699.EightJetPairMask
public import Erdos699.EightJetGap606165
public import Erdos699.EightJetGap21606166
public import Erdos699.EightJetGap22606166
public import Erdos699.EightJetGap20606166
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Four price certificates for the sixth and second rows -/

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

def g606165 (u : Bool) : Holes := if u then ({1,5,6},∅) else ({0,1,5},∅)

private def w606165 (u : Bool) : Plan :=
  if u then ⟨[33,26,20,25,20,10,19,12],[12,7,6,3],[10,6,5,2]⟩
  else ⟨[33,26,20,25,20,10,19,12],[10,6,5,2],[12,7,6,3]⟩

private def t606165 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(81,118),(117,183),(39,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(120,236),(78,170),(60,482)]) (.tip 6 [(60,236),(96,183),(60,207)]) null)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(120,758),(60,93)]) (.tip 6 [(60,758),(60,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728471,0,0,698441⟩ (.tip 6 [(60,730),(60,94)]) null null (.tip 6 [(60,730),(60,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,792204,676035⟩ null null (.tip 6 [(120,726),(78,670)]) (.tip 6 [(138,79),(60,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(120,86),(18,79),(60,75)]) (.tip 6 [(138,79),(60,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696160,0,826593,0⟩ (.tip 6 [(120,89),(78,653)]) null (.tip 6 [(120,706),(18,78),(60,75)]) null) (.tip 6 [(120,706),(18,79),(60,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(120,730),(18,670),(60,74)]) null (.tip 6 [(60,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(138,91),(60,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(156,719)]) (.tip 6 [(60,166),(60,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(60,4),(60,94)]) (.tip 6 [(60,32),(60,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(120,736),(78,17)]) null null (.tip 6 [(156,17),(60,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(156,719),(60,94)]) (.tip 6 [(42,31),(156,0),(60,94)])) (.tip 6 [(156,719),(60,94)]) null) null)) null null (.cut 72 ⟨769894,0,726943,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(156,162)]) (.tip 6 [(138,0),(60,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(156,162),(60,94)]) null null (.tip 6 [(156,162),(18,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675328,754778,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(60,730),(60,94)]) (.tip 6 [(42,25),(156,731),(60,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(156,756),(60,94)]) (.tip 6 [(60,730),(138,756),(60,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(120,730)]) (.tip 6 [])) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(156,731)]))) (.tip 6 [(156,756)]) null)) null (.tip 6 [(42,736),(156,96),(60,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(156,756),(60,94)]) (.tip 6 [(60,736),(60,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(156,727),(60,94)]) null null (.tip 6 [(156,727),(60,94)])) (.tip 6 [(156,162),(60,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(156,162),(60,94)]) null null (.tip 6 [(138,162),(60,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(102,145),(96,744),(60,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(156,150)]) (.tip 6 [(102,145),(96,77),(60,93)]) null null) null) (.cut 94 ⟨728471,0,0,698441⟩ (.tip 6 [(60,145),(60,94)]) null null (.tip 6 [(60,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(156,752)]) (.tip 6 [(102,84),(96,705),(60,93)]) null null) null) null))

private theorem valid606165 : ProductTree.inspect HighTotal.rows
    ⟨10,26,33,20⟩ 63928421 ⟨800899,820199,833899,844599⟩ t606165 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606165 : forbidden 2 n j g606165 :=
  reject_pair hij hj hbad hr 2 g606165 Gap606165.sample w606165 50001827 63928421
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606165)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606165.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g21606166 (u : Bool) : Holes := if u then ({0,5,6},{1}) else ({0,1,6},{1})

private def w21606166 (u : Bool) : Plan :=
  if u then ⟨[32,24,23,24,19,10,18,12],[11,7,6,3],[10,4,5,2]⟩
  else ⟨[32,24,23,24,19,10,18,12],[10,4,5,2],[11,7,6,3]⟩

private def t21606166 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584157,811189⟩ null null (.cut 197 ⟨623017,791511,0,824681⟩ (.tip 6 [(93,118),(99,183),(45,273)]) (.tip 6 [(138,118),(60,114)]) null (.tip 6 [(78,746),(84,183),(60,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(138,236),(54,170),(60,114)]) (.tip 6 [(78,236),(84,183),(60,207)]) null)) (.cut 141 ⟨713600,0,0,807250⟩ (.tip 6 [(138,758),(60,93)]) null null (.tip 6 [(138,236),(60,93)])) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(78,736),(60,94)]) (.cut 94 ⟨746991,0,0,679922⟩ (.tip 6 [(78,730),(60,94)]) null null (.tip 6 [(60,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803328,671083⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(138,717),(54,670)]) (.tip 6 [(132,79),(60,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(132,86),(60,75)]) (.tip 6 [(132,79),(60,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(138,89),(54,75)]) (.tip 6 [(132,706),(60,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(132,670),(60,74)]) null (.tip 6 [(60,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(138,145),(54,91),(60,8)]) (.tip 6 [(78,145),(60,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(78,166),(114,719),(60,94)]) (.tip 6 [(48,28),(144,719),(60,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(108,29),(84,719),(60,34)]) (.tip 6 [(78,29),(60,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,166),(144,719)]) (.tip 6 [(78,166),(60,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(78,30),(60,94)]) (.tip 6 [(60,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(78,736),(60,94)]) (.tip 6 [(60,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(48,30),(144,0)]) (.tip 6 [(108,30),(84,719),(60,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(78,30),(60,94)]) (.tip 6 [(48,32),(144,0),(60,94)])) null null) (.tip 6 [(144,719),(60,94)]) null) null))) null null (.cut 72 ⟨770118,0,726719,0⟩ (.tip 6 [(144,162),(12,94),(48,72)]) null (.tip 6 [(144,162),(60,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(78,730),(60,94)]) (.tip 6 [(48,25),(144,731),(60,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(78,736),(60,94)]) (.tip 6 [(48,730),(144,756),(60,94)])) (.tip 6 [(138,730),(54,756)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(138,730)]) (.tip 6 [(48,25),(144,731)])) (.tip 6 [(144,756)]) null)) null (.tip 6 [(48,736),(144,96),(60,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(48,736),(144,756),(60,94)]) (.tip 6 [(78,736),(60,94)]) null) (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(78,736),(114,19),(60,94)]) null null (.tip 6 [(144,19),(60,94)])) (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(48,672),(144,162),(60,94)]) null null (.tip 6 [(144,162),(60,94)])) null) null) null) null (.cut 94 ⟨746896,0,0,680017⟩ (.tip 6 [(144,162),(60,94)]) null null (.tip 6 [(144,162),(12,94),(48,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(108,145),(84,744),(60,732)]) (.tip 6 [(138,145),(54,91),(60,93)]) null null) (.cut 77 ⟨0,732455,691730,0⟩ null (.tip 6 [(108,145),(84,77),(60,93)]) (.tip 6 [(108,84),(84,150),(60,93)]) null) null) (.cut 94 ⟨725181,0,0,701732⟩ (.tip 6 [(138,145),(60,9)]) null null (.tip 6 [(60,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(48,84),(144,752)]) (.tip 6 [(108,84),(84,705),(60,93)]) null null) null) null))

private theorem valid21606166 : ProductTree.inspect HighTotal.rows
    ⟨10,24,32,23⟩ 63914457 ⟨800899,820199,833899,844599⟩ t21606166 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed21606166 : forbidden 2 n j g21606166 :=
  reject_pair hij hj hbad hr 2 g21606166 Gap21606166.sample w21606166 50001827 63914457
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid21606166)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap21606166.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g22606166 (u : Bool) : Holes := if u then ({0,5,6},{0}) else ({0,1,6},{2})

private def w22606166 (u : Bool) : Plan :=
  if u then ⟨[43,34,30,33,26,14,24,16],[13,12,8,4],[14,9,5,3]⟩
  else ⟨[43,34,30,33,26,14,24,16],[14,9,5,3],[13,12,8,4]⟩

private def t22606166 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 197 ⟨623608,791511,0,824091⟩ (.tip 6 [(117,118),(141,183),(63,273)]) (.tip 6 [(180,118),(84,114)]) null (.tip 6 [(96,747),(120,183),(84,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(180,236),(78,170),(84,114)]) (.tip 6 [(96,236),(120,183),(84,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(180,758),(84,93)]) (.tip 6 [(96,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(96,736),(84,94)]) (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(96,730),(84,94)]) null (.tip 6 [(96,736),(84,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803503,670908⟩ null null (.tip 6 [(180,717),(78,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(174,86),(84,75)]) (.tip 6 [(174,79),(84,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(180,89),(78,75)]) (.tip 6 [(174,706),(84,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(174,670),(84,74)]) null (.tip 6 [(84,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(180,145),(78,91),(84,8)]) (.tip 6 [(96,145),(84,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(180,166),(78,719),(84,9)]) null null (.tip 6 [(204,719),(84,94)])) (.tip 6 [(54,29),(204,719),(84,94)])) (.tip 6 [(54,166),(204,719),(84,94)]) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 33 ⟨0,0,733500,713114⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(96,30),(84,94)]) (.tip 6 [(54,5),(204,17),(84,94)])) (.tip 6 [(96,736),(162,17),(84,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(138,30),(120,0),(84,34)]) (.tip 6 [(54,30),(204,0),(84,94)]) null null) (.tip 6 [(204,719),(84,94)]) null) null))) null null (.cut 72 ⟨770422,0,726415,0⟩ (.tip 6 [(204,162),(30,94),(54,72)]) null (.tip 6 [(204,162),(84,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675377,754730,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730),(84,94)]) (.tip 6 [(54,25),(204,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(54,736),(204,756),(84,94)]) (.tip 6 [(96,730),(162,756),(84,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(180,730),(78,731)]) (.tip 6 [(204,756)]) null)) null (.tip 6 [(54,736),(204,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(54,736),(204,756),(84,94)]) (.tip 6 [(96,736),(84,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(54,736),(204,727),(84,94)]) null null (.tip 6 [(204,727),(84,94)])) (.tip 6 [(204,162),(84,94)]) null) null) null) null (.cut 94 ⟨748070,0,0,678843⟩ (.tip 6 [(204,162),(84,94)]) null null (.tip 6 [(174,162),(84,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(138,145),(120,744),(84,732)]) (.tip 6 [(180,145),(78,91),(84,93)]) null null) (.cut 77 ⟨0,732812,691373,0⟩ null (.tip 6 [(138,145),(120,77),(84,93)]) (.tip 6 [(138,84),(120,150),(84,93)]) null) null) (.cut 94 ⟨726827,0,0,700087⟩ (.tip 6 [(96,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(54,84),(204,752)]) (.tip 6 [(138,84),(120,705),(84,93)]) null null) null) null))

private theorem valid22606166 : ProductTree.inspect HighTotal.rows
    ⟨14,34,43,30⟩ 86899837 ⟨800899,820199,833899,844599⟩ t22606166 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed22606166 : forbidden 2 n j g22606166 :=
  reject_pair hij hj hbad hr 2 g22606166 Gap22606166.sample w22606166 65001827 86899837
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid22606166)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap22606166.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g20606166 (u : Bool) : Holes := if u then ({0,5,6},{2}) else ({0,1,6},{0})

private def w20606166 (u : Bool) : Plan :=
  if u then ⟨[43,33,31,33,26,14,24,16],[15,12,6,4],[12,9,7,2]⟩
  else ⟨[43,33,31,33,26,14,24,16],[12,9,7,2],[15,12,6,4]⟩

private def t20606166 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584115,811231⟩ null null (.cut 197 ⟨623152,791511,0,824547⟩ (.tip 6 [(123,118),(135,183),(63,273)]) (.tip 6 [(186,118),(84,114)]) null (.tip 6 [(102,746),(114,183),(84,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(186,236),(72,170),(84,114)]) (.tip 6 [(102,236),(114,183),(84,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(186,758),(84,93)]) (.tip 6 [(102,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(102,736),(84,94)]) (.tip 6 [(102,730),(84,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791137,677102⟩ null null (.tip 6 [(186,726),(72,670)]) (.tip 6 [(174,717),(84,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(186,86),(72,75)]) (.tip 6 [(174,79),(84,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(186,89),(72,75)]) (.tip 6 [(174,706),(84,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(186,730),(72,74)]) null (.tip 6 [(84,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(186,145),(72,91),(84,8)]) (.tip 6 [(102,145),(84,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(102,166),(156,719),(84,94)]) (.tip 6 [(60,28),(198,719),(84,94)])) (.tip 6 [(60,29),(198,719),(84,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(198,719)]) (.tip 6 [(102,166),(84,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(102,30),(84,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(102,736),(84,94)]) (.tip 6 [(84,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(144,30),(114,0),(84,34)]) (.tip 6 [(60,30),(198,0),(84,94)]) null null) (.tip 6 [(198,719),(84,94)]) null) null))) null null (.cut 72 ⟨770422,0,726415,0⟩ (.tip 6 [(198,162),(24,94),(60,72)]) null (.tip 6 [(198,162),(84,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674966,755140,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(102,730),(84,94)]) (.tip 6 [(60,25),(198,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(198,756),(84,94)]) (.tip 6 [(186,730),(72,756)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(186,730),(72,731)]) (.tip 6 [(198,756)]) null)) null (.tip 6 [(60,736),(198,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(198,756),(84,94)]) (.tip 6 [(102,736),(84,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(60,736),(198,727),(84,94)]) null null (.tip 6 [(198,727),(84,94)])) (.tip 6 [(198,162),(84,94)]) null) null) null) null (.cut 94 ⟨747521,0,0,679391⟩ (.tip 6 [(198,162),(84,94)]) null null (.tip 6 [(198,162),(24,94),(60,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(144,145),(114,744),(84,732)]) (.tip 6 [(186,145),(72,91),(84,93)]) null null) (.cut 77 ⟨0,732610,691575,0⟩ null (.tip 6 [(144,145),(114,77),(84,93)]) (.tip 6 [(144,84),(114,150),(84,93)]) null) null) (.cut 94 ⟨726057,0,0,700855⟩ (.tip 6 [(102,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(198,752)]) (.tip 6 [(144,84),(114,705),(84,93)]) null null) null) null))

private theorem valid20606166 : ProductTree.inspect HighTotal.rows
    ⟨14,33,43,31⟩ 86897839 ⟨800899,820199,833899,844599⟩ t20606166 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed20606166 : forbidden 2 n j g20606166 :=
  reject_pair hij hj hbad hr 2 g20606166 Gap20606166.sample w20606166 66001827 86897839
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid20606166)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap20606166.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
