module

public import Erdos699.EightJetGapBase
public import Erdos699.EightJetGap606266
public import Erdos699.EightJetGap60616571
public import Erdos699.EightJetGap616572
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

def g606266 (u : Bool) : Holes := if u then ({0,4,6},∅) else ({0,2,6},∅)

private def w606266 (u : Bool) : Plan :=
  if u then ⟨[32,25,21,24,19,11,17,12],[12,10,7,4],[11,9,4,3]⟩
  else ⟨[32,25,21,24,19,11,17,12],[11,9,4,3],[12,10,7,4]⟩

private def t606266 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574716,829750⟩ null null (.tip 6 [(60,233),(84,183),(66,273)]) (.tip 6 [(60,758),(84,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(126,236),(66,170),(66,302)]) (.tip 6 [(60,236),(84,183),(66,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(126,758),(66,93)]) (.tip 6 [(60,758),(66,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨729604,0,0,697310⟩ (.tip 6 [(60,730),(66,94)]) null null (.tip 6 [(60,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791720,676519⟩ null null (.tip 6 [(126,726),(66,670)]) (.tip 6 [(126,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(126,86),(66,75)]) (.tip 6 [(126,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(126,89),(66,75)]) (.tip 6 [(126,706),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(126,730),(66,74)]) null (.tip 6 [(66,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(132,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(150,719)]) (.tip 6 [(60,166),(66,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(60,4),(66,94)]) (.tip 6 [(60,32),(66,94)])) (.tip 6 [(60,736),(132,17),(66,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(150,719),(66,94)]) (.tip 6 [(42,31),(150,0),(66,94)])) (.tip 6 [(150,719),(66,94)]) null) null)) null null (.cut 72 ⟨770767,0,726070,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(150,162),(66,94)]) null null (.tip 6 [(126,162),(66,72)])) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(150,162),(66,94)]) null null (.tip 6 [(150,162),(24,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675211,754895,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(60,730),(66,94)]) (.tip 6 [(42,25),(150,731),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(150,756),(66,94)]) (.tip 6 [(60,730),(132,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(126,730)]) (.tip 6 [(42,25),(150,731)])) (.tip 6 [(150,756)]) null)) null (.tip 6 [(42,736),(150,96),(66,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(150,756),(66,94)]) (.tip 6 [(60,736),(66,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(150,727),(66,94)]) null null (.tip 6 [(150,727),(66,94)])) (.tip 6 [(150,162),(66,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(150,162),(66,94)]) null null (.tip 6 [(126,162),(66,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(108,145),(84,744),(66,93)]) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(42,145),(150,150)]) (.tip 6 [(126,145),(66,93)]) null null) null) (.cut 94 ⟨729604,0,0,697310⟩ (.tip 6 [(60,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(150,752)]) (.tip 6 [(108,84),(84,705),(66,93)]) null null) null) null))

private theorem valid606266 : ProductTree.inspect HighTotal.rows
    ⟨11,25,32,21⟩ 63948443 ⟨800899,820199,833899,844599⟩ t606266 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606266 : blocked n j g606266 :=
  reject hij hj hbad hr g606266 Gap606266.sample w606266 37001827 63948443
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606266)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606266.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g60616571 (u : Bool) : Holes := if u then ({1,5,6},{6}) else ({0,1,5},{1})

private def w60616571 (u : Bool) : Plan :=
  if u then ⟨[26,19,15,18,15,8,14,10],[10,6,5,3],[8,4,4,2]⟩
  else ⟨[26,19,15,18,15,8,14,10],[8,4,4,2],[10,6,5,3]⟩

private def t60616571 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 236 ⟨0,0,588336,810219⟩ null null (.tip 6 [(66,758),(90,183),(24,273)]) (.tip 6 [(66,236),(90,183),(24,207)])) (.tip 6 [(90,758),(48,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨730048,0,0,696865⟩ (.tip 6 [(42,730),(48,94)]) null null (.tip 6 [(42,730),(48,94)])) (.cut 74 ⟨724872,0,774907,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(90,726),(18,670),(48,61)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 76 ⟨706331,0,807247,0⟩ (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(90,86),(18,79),(48,76)]) (.tip 6 [(90,88),(18,79),(48,73)])) null (.tip 6 [(90,86),(18,79),(48,75)]) null) (.tip 6 [(108,79),(48,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(90,89),(66,653)]) null (.tip 6 [(90,706),(18,78),(48,75)]) null) (.cut 73 ⟨703789,0,809877,0⟩ (.tip 6 [(90,706),(66,79)]) null (.tip 6 [(108,79),(48,75)]) null) null)) null (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(90,730),(48,74)]) null (.tip 6 [(48,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(42,145),(114,91),(48,94)]) (.tip 6 [(42,166),(114,719),(48,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(42,4),(48,94)]) (.tip 6 [(42,736),(114,17),(48,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,4),(114,162)]) (.tip 6 [(42,4),(114,0),(48,94)]) null null) null)) null null (.cut 72 ⟨770005,0,726832,0⟩ (.tip 6 [(114,162),(6,94),(42,72)]) null (.tip 6 [(114,162),(48,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(42,730),(48,94)]) (.cut 74 ⟨727928,0,771851,0⟩ (.tip 6 [(114,731),(42,74)]) null (.tip 6 [(42,26),(114,731),(48,94)]) null)) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(114,756),(48,94)]) (.tip 6 [(90,730),(66,756)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(90,730)]) (.tip 6 [])) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(114,731)]))) (.tip 6 [(114,756)]) null)) null (.tip 6 [(42,736),(114,96),(48,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(114,756),(48,94)]) (.tip 6 [(42,736),(48,94)]) null) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(42,736),(114,19),(48,94)]) (.tip 6 [(42,672),(114,162),(48,94)]) null) null) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(114,162),(48,94)]) null null (.tip 6 [(108,162),(48,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(90,145),(66,744),(48,93)]) (.tip 6 [(90,145),(66,150),(48,93)]) null) (.cut 94 ⟨730048,0,0,696865⟩ (.tip 6 [(42,145),(48,94)]) null null (.tip 6 [(48,94)])) null null) (.tip 6 [(42,84),(114,752),(48,94)]) null) null))

private theorem valid60616571 : ProductTree.inspect HighTotal.rows
    ⟨8,19,26,15⟩ 48936839 ⟨800899,820199,833899,844599⟩ t60616571 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed60616571 : blocked n j g60616571 :=
  reject hij hj hbad hr g60616571 Gap60616571.sample w60616571 34001827 48936839
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid60616571)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap60616571.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g616572 (u : Bool) : Holes := if u then ({1,5},{5}) else ({1,5},{2})

private def w616572 (u : Bool) : Plan :=
  if u then ⟨[35,28,22,25,20,11,16,13],[13,9,7,4],[13,9,5,3]⟩
  else ⟨[35,28,22,25,20,11,16,13],[13,9,5,3],[13,9,7,4]⟩

private def t616572 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574968,829497⟩ null null (.tip 6 [(66,233),(102,183),(66,273)]) (.tip 6 [(66,758),(102,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(132,236),(78,170),(66,302)]) (.tip 6 [(66,236),(102,183),(66,207)]) null)) (.tip 6 [(132,758),(66,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,730),(66,94)]) null null (.tip 6 [(66,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791983,676256⟩ null null (.tip 6 [(132,726),(78,670)]) (.tip 6 [(144,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(132,86),(12,79),(66,75)]) (.tip 6 [(144,79),(66,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(132,89),(12,653),(66,75)]) (.tip 6 [(132,706),(12,79),(66,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(132,730),(12,670),(66,74)]) null (.tip 6 [(66,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(144,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(168,719)]) (.tip 6 [(66,166),(66,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,32),(66,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(132,736),(78,17)]) null null (.tip 6 [(168,17),(66,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(168,719),(66,94)]) (.tip 6 [(42,31),(168,0),(66,94)])) (.tip 6 [(168,719),(66,94)]) null) null)) null null (.cut 72 ⟨770160,0,726677,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(168,162)]) (.tip 6 [(144,0),(66,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(168,162),(24,13),(42,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(66,94)]) (.tip 6 [(42,25),(168,731),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,730),(144,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(42,25),(168,731)])) (.tip 6 [(168,756)]) null)) null (.tip 6 [(42,736),(168,96),(66,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,736),(66,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(168,727),(66,94)]) null null (.tip 6 [(168,727),(66,94)])) (.tip 6 [(168,162),(66,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(168,162),(66,94)]) null null (.tip 6 [(144,162),(66,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(108,145),(102,744),(66,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(168,150)]) (.tip 6 [(108,145),(102,77),(66,93)]) null null) null) (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(168,752)]) (.tip 6 [(108,84),(102,705),(66,93)]) null null) null) null))

private theorem valid616572 : ProductTree.inspect HighTotal.rows
    ⟨11,28,35,22⟩ 68952347 ⟨800899,820199,833899,844599⟩ t616572 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed616572 : blocked n j g616572 :=
  reject hij hj hbad hr g616572 Gap616572.sample w616572 38001827 68952347
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid616572)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap616572.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
