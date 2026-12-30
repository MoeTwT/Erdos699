module

public import Erdos699.EightJetSevenForFourRules
public import Erdos699.EightJetGap606165
public import Erdos699.EightJetRise60616671
public import Erdos699.EightJetRise60616676
public import Erdos699.EightJetRise6061667077
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Four reflected exclusions on rows six and seven -/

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

private def risePlan606165 (u : Bool) : Plan :=
  if u then ⟨[33,26,20,25,20,10,19,12],[12,7,6,3],[10,6,5,2]⟩
  else ⟨[33,26,20,25,20,10,19,12],[10,6,5,2],[12,7,6,3]⟩

private def riseTree606165 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(81,118),(117,183),(39,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(120,236),(78,170),(60,482)]) (.tip 6 [(60,236),(96,183),(60,207)]) null)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(120,758),(60,93)]) (.tip 6 [(60,758),(60,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728471,0,0,698441⟩ (.tip 6 [(60,730),(60,94)]) null null (.tip 6 [(60,730),(60,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,792204,676035⟩ null null (.tip 6 [(120,726),(78,670)]) (.tip 6 [(138,79),(60,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(120,86),(18,79),(60,75)]) (.tip 6 [(138,79),(60,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696160,0,826593,0⟩ (.tip 6 [(120,89),(78,653)]) null (.tip 6 [(120,706),(18,78),(60,75)]) null) (.tip 6 [(120,706),(18,79),(60,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(120,730),(18,670),(60,74)]) null (.tip 6 [(60,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(138,91),(60,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(156,719)]) (.tip 6 [(60,166),(60,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(60,4),(60,94)]) (.tip 6 [(60,32),(60,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(120,736),(78,17)]) null null (.tip 6 [(156,17),(60,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(156,719),(60,94)]) (.tip 6 [(42,31),(156,0),(60,94)])) (.tip 6 [(156,719),(60,94)]) null) null)) null null (.cut 72 ⟨769894,0,726943,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(156,162)]) (.tip 6 [(138,0),(60,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(156,162),(60,94)]) null null (.tip 6 [(156,162),(18,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675328,754778,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(60,730),(60,94)]) (.tip 6 [(42,25),(156,731),(60,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(156,756),(60,94)]) (.tip 6 [(60,730),(138,756),(60,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(120,730)]) (.tip 6 [])) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(156,731)]))) (.tip 6 [(156,756)]) null)) null (.tip 6 [(42,736),(156,96),(60,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(156,756),(60,94)]) (.tip 6 [(60,736),(60,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(156,727),(60,94)]) null null (.tip 6 [(156,727),(60,94)])) (.tip 6 [(156,162),(60,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(156,162),(60,94)]) null null (.tip 6 [(138,162),(60,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(102,145),(96,744),(60,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(156,150)]) (.tip 6 [(102,145),(96,77),(60,93)]) null null) null) (.cut 94 ⟨728471,0,0,698441⟩ (.tip 6 [(60,145),(60,94)]) null null (.tip 6 [(60,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(156,752)]) (.tip 6 [(102,84),(96,705),(60,93)]) null null) null) null))

private theorem riseValid606165 : ProductTree.inspect HighTotal.rows
    ⟨10,26,33,20⟩ 63928421 ⟨800899,820199,833899,844599⟩ riseTree606165 = true := by
  decide +kernel

include hij hj hbad hr in
theorem riseClosed606165 : blocked n j rise606165 :=
  reject hij hj hbad hr rise606165 Gap606165.sample risePlan606165 50001827 63928421
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 riseValid606165)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606165.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

private def risePlan60616671 (u : Bool) : Plan :=
  if u then ⟨[37,30,22,29,23,11,22,15],[12,10,7,3],[11,5,5,1]⟩
  else ⟨[37,30,22,29,23,11,22,15],[11,5,5,1],[12,10,7,3]⟩

private def riseTree60616671 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(87,118),(135,183),(45,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(132,236),(90,170),(66,482)]) (.tip 6 [(66,236),(114,183),(66,207)]) null)) (.cut 732 ⟨672328,712502,0,0⟩ (.tip 6 [(132,758),(66,93)]) (.tip 6 [(66,758),(66,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(132,730)]) null null (.tip 6 [(66,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,804425,669986⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(132,717),(90,670)]) (.tip 6 [(156,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(132,86),(24,79),(66,75)]) (.tip 6 [(156,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(132,89),(24,653),(66,75)]) (.tip 6 [(132,706),(24,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(156,670),(66,74)]) null (.tip 6 [(66,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(156,91),(66,94)]) (.tip 6 [(42,166),(180,719),(66,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,736),(156,17),(66,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,4),(180,162)]) (.tip 6 [(42,4),(180,0),(66,94)]) null null) null)) null null (.cut 72 ⟨769758,0,727080,0⟩ (.tip 6 [(180,162),(66,94)]) null (.tip 6 [(180,162),(66,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(66,94)]) (.tip 6 [(66,730),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(180,731),(42,74)]) null (.tip 6 [(66,94)]) null)) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(66,730),(156,756),(66,94)]) (.tip 6 [(42,736),(180,756),(66,94)]) null) null) null (.cut 94 ⟨749244,0,0,677669⟩ (.tip 6 [(66,736),(66,94)]) null null (.tip 6 [(66,72)])) null) (.cut 94 ⟨749244,0,0,677669⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(42,736),(180,727),(66,94)]) (.tip 6 [(42,672),(180,162),(66,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(180,727),(66,94)]) null (.tip 6 [(156,162),(66,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(108,145),(114,744),(66,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(180,150)]) (.tip 6 [(108,145),(114,77),(66,93)]) null null) null) (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(66,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(42,84),(180,752)]) (.tip 6 [(108,84),(114,705),(66,93)]) null null) null) null))

private theorem riseValid60616671 : ProductTree.inspect HighTotal.rows
    ⟨11,30,37,22⟩ 71900175 ⟨800899,820199,833899,844599⟩ riseTree60616671 = true := by
  decide +kernel

include hij hj hbad hr in
theorem riseClosed60616671 : blocked n j rise60616671 :=
  reject hij hj hbad hr rise60616671 Rise60616671.sample risePlan60616671 63001827 71900175
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 riseValid60616671)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rise60616671.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

private def risePlan60616676 (u : Bool) : Plan :=
  if u then ⟨[56,44,35,43,34,18,31,23],[18,13,9,4],[18,11,9,4]⟩
  else ⟨[56,44,35,43,34,18,31,23],[18,11,9,4],[18,13,9,4]⟩

private def riseTree60616676 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,575001,829464⟩ null null (.tip 6 [(102,233),(156,183),(108,273)]) (.tip 6 [(102,758),(156,183),(108,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(210,236),(126,170),(108,302)]) (.tip 6 [(102,236),(156,183),(108,207)]) null)) (.tip 6 [(210,758),(108,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨729156,0,0,697757⟩ (.tip 6 [(102,730),(108,94)]) null null (.tip 6 [(102,730),(108,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,792018,676221⟩ null null (.tip 6 [(210,726),(126,670)]) (.tip 6 [(228,79),(108,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(210,86),(18,79),(108,75)]) (.tip 6 [(228,79),(108,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696496,0,826257,0⟩ (.tip 6 [(210,89),(126,653)]) null (.tip 6 [(210,706),(18,78),(108,75)]) null) (.tip 6 [(210,706),(18,79),(108,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(210,730),(18,670),(108,74)]) null (.tip 6 [(108,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(102,145),(234,91),(108,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(72,166),(264,719)]) (.tip 6 [(102,166),(108,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(102,4),(108,94)]) (.tip 6 [(102,32),(108,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(102,736),(108,94)]) (.tip 6 [(108,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(264,719),(108,94)]) (.tip 6 [(72,4),(264,719),(108,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(180,31),(156,0),(108,34)]) (.tip 6 [(72,31),(264,0),(108,94)]) null null)) (.tip 6 [(264,719),(108,94)]) null) null)) null null (.cut 72 ⟨770326,0,726511,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(264,162)]) (.tip 6 [(228,0),(108,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(264,162),(108,94)]) null null (.tip 6 [(264,162),(36,13),(72,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675289,754817,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(102,730),(108,94)]) (.tip 6 [(72,25),(264,731),(108,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(72,736),(264,756),(108,94)]) (.tip 6 [(102,730),(234,756),(108,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(210,730)]) (.tip 6 [])) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(264,731)]))) (.tip 6 [(264,756)]) null)) null (.tip 6 [(72,736),(264,96),(108,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(72,736),(264,756),(108,94)]) (.tip 6 [(102,736),(108,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(102,736),(108,94)]) (.tip 6 [(102,736),(234,18),(108,94)]) null) null null (.tip 6 [(264,727),(108,94)])) (.tip 6 [(264,162),(108,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(264,162),(108,94)]) null null (.tip 6 [(228,162),(108,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(180,145),(156,744),(108,93)]) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(72,145),(264,150)]) (.tip 6 [(210,145),(108,93)]) null null) null) (.cut 94 ⟨729156,0,0,697757⟩ (.tip 6 [(102,145),(108,94)]) null null (.tip 6 [(108,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(72,84),(264,752)]) (.tip 6 [(180,84),(156,705),(108,93)]) null null) null) null))

private theorem riseValid60616676 : ProductTree.inspect HighTotal.rows
    ⟨18,44,56,35⟩ 109883161 ⟨800899,820199,833899,844599⟩ riseTree60616676 = true := by
  decide +kernel

include hij hj hbad hr in
theorem riseClosed60616676 : blocked n j rise60616676 :=
  reject hij hj hbad hr rise60616676 Rise60616676.sample risePlan60616676 88001827 109883161
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 riseValid60616676)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rise60616676.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

private def risePlan6061667077 (u : Bool) : Plan :=
  if u then ⟨[33,25,19,30,24,9,25,17],[8,8,5,2],[6,4,3,0]⟩
  else ⟨[33,25,19,30,24,9,25,17],[6,4,3,0],[8,8,5,2]⟩

private def riseTree6061667077 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 236 ⟨0,0,588361,810193⟩ null null (.tip 6 [(81,758),(117,183),(33,273)]) (.tip 6 [(81,236),(117,183),(33,207)])) (.tip 6 [(114,758),(54,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(60,736),(54,94)]) (.cut 794 ⟨746000,0,755586,0⟩ (.tip 6 [(60,730),(54,94)]) null (.tip 6 [(60,736),(54,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(114,717),(84,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(114,86),(30,79),(54,75)]) (.tip 6 [(114,88),(30,79),(54,75)])) (.tip 6 [(144,79),(54,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(114,89),(84,653)]) null (.tip 6 [(114,706),(30,78),(54,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(114,706),(30,78),(54,75)]) (.tip 6 [(144,79),(54,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(144,670),(54,74)]) null (.tip 6 [(54,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(138,91),(54,94)]) (.tip 6 [(48,166),(150,719),(54,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(60,4),(54,94)]) (.tip 6 [(60,736),(138,17),(54,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(48,4),(150,719),(54,94)]) (.tip 6 [(48,31),(150,0),(54,94)])) (.tip 6 [(150,719),(54,94)]) null) null)) null null (.cut 72 ⟨769156,0,727681,0⟩ (.tip 6 [(150,162),(54,94)]) null (.tip 6 [(150,162),(54,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(60,730),(54,94)]) (.cut 731 ⟨0,661901,771870,0⟩ null (.tip 6 [(48,730),(150,731),(54,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(114,730)]) (.tip 6 [])) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(150,731),(48,74)]))) null (.tip 6 [(54,94)]) null) null)) (.cut 730 ⟨0,0,760536,697479⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(60,730),(138,756),(54,94)]) (.tip 6 [(48,736),(150,756),(54,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,730),(84,756)]) null (.tip 6 [(54,94)]) null) (.tip 6 [(150,756),(54,94)]) null)) null) null (.cut 94 ⟨748321,0,0,678592⟩ (.tip 6 [(60,736),(54,94)]) null null (.tip 6 [(54,72)])) null) (.cut 94 ⟨748321,0,0,678592⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(48,736),(150,727),(54,94)]) (.tip 6 [(48,672),(150,162),(54,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(150,727),(54,94)]) null (.tip 6 [(144,162),(54,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(102,145),(96,744),(54,93)]) (.cut 77 ⟨0,732523,691663,0⟩ null (.tip 6 [(102,145),(96,77),(54,93)]) (.tip 6 [(102,84),(96,150),(54,93)]) null) null) (.cut 94 ⟨727178,0,0,699734⟩ (.tip 6 [(60,145),(54,94)]) null null (.tip 6 [(54,94)])) null null) (.tip 6 [(48,84),(150,752),(54,94)]) null) null))

private theorem riseValid6061667077 : ProductTree.inspect HighTotal.rows
    ⟨9,25,33,19⟩ 61842281 ⟨800899,820199,833899,844599⟩ riseTree6061667077 = true := by
  decide +kernel

include hij hj hbad hr in
theorem riseClosed6061667077 : blocked n j rise6061667077 :=
  reject hij hj hbad hr rise6061667077 Rise6061667077.sample risePlan6061667077 84001827 61842281
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 riseValid6061667077)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rise6061667077.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
