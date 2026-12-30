module

public import Erdos699.EightJetGapBase
public import Erdos699.EightJetGap606165707677
public import Erdos699.EightJetGap606166707176
public import Erdos699.EightJetGap606166707177
public import Erdos699.EightJetGap606166717677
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

def g606165707677 (u : Bool) : Holes := if u then ({1,5,6},{0,1,7}) else ({0,1,5},{0,6,7})

private def w606165707677 (u : Bool) : Plan :=
  if u then ⟨[14,10,8,11,9,4,10,7],[4,1,2,1],[3,2,2,1]⟩
  else ⟨[14,10,8,11,9,4,10,7],[3,2,2,1],[4,1,2,1]⟩

private def t606165707677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,588456,810098⟩ null null (.tip 6 [(36,758),(48,183),(12,273)]) (.tip 6 [(36,236),(48,183),(12,207)])) (.tip 6 [(48,758),(24,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨728472,0,0,698440⟩ (.tip 6 [(24,730),(24,94)]) null null (.tip 6 [(24,730),(24,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(48,726),(36,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 73 ⟨704298,0,809368,0⟩ (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(48,86),(36,79)]) (.tip 6 [(48,88),(12,79),(24,73)])) null (.tip 6 [(48,86),(12,79),(24,75)]) null) (.tip 6 [(60,79),(24,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(48,89),(36,653)]) null (.tip 6 [(48,706),(12,78),(24,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(48,706),(12,78),(24,75)]) (.tip 6 [(60,79),(24,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(48,730),(12,670),(24,74)]) null (.tip 6 [(24,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(24,145),(60,91),(24,94)]) (.tip 6 [(24,166),(60,719),(24,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(24,4),(24,94)]) (.tip 6 [(24,736),(60,17),(24,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(24,4),(60,162)]) (.tip 6 [(24,4),(60,0),(24,94)]) null null) null)) null null (.cut 72 ⟨769477,0,727360,0⟩ (.tip 6 [(60,162),(24,94)]) null (.tip 6 [(60,162),(24,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(24,730),(24,94)]) (.tip 6 [(24,26),(60,731),(24,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(24,736),(60,756),(24,94)]) (.tip 6 [(48,730),(36,756)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(48,730)]) (.tip 6 [(24,26),(60,731)])) (.tip 6 [(60,756)]) null)) null (.tip 6 [(24,736),(60,96),(24,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(24,736),(60,756),(24,94)]) null null (.tip 6 [(60,756),(24,94)])) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(24,736),(60,19),(24,94)]) (.tip 6 [(24,672),(60,162),(24,94)]) null) null) null) null (.cut 94 ⟨749244,0,0,677669⟩ (.tip 6 [(60,162),(24,94)]) null null (.tip 6 [(60,162),(24,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(48,145),(36,744),(24,93)]) (.tip 6 [(48,145),(36,150),(24,93)]) null) (.cut 94 ⟨728472,0,0,698440⟩ (.tip 6 [(24,145),(24,94)]) null null (.tip 6 [(24,94)])) null null) (.tip 6 [(24,84),(60,752),(24,94)]) null) null))

private theorem valid606165707677 : ProductTree.inspect HighTotal.rows
    ⟨4,10,14,8⟩ 25923411 ⟨800899,820199,833899,844599⟩ t606165707677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606165707677 : blocked n j g606165707677 :=
  reject hij hj hbad hr g606165707677 Gap606165707677.sample w606165707677 31001827 25923411
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606165707677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606165707677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g606166707176 (u : Bool) : Holes := if u then ({0,5,6},{1,6,7}) else ({0,1,6},{0,1,6})

private def w606166707176 (u : Bool) : Plan :=
  if u then ⟨[13,9,7,11,9,4,10,8],[4,3,3,2],[2,0,1,0]⟩
  else ⟨[13,9,7,11,9,4,10,8],[2,0,1,0],[4,3,3,2]⟩

private def t606166707176 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.tip 6 [(33,758),(45,183),(9,273)]) (.tip 6 [(42,758),(24,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,730),(24,47)]) null null (.tip 6 [(18,730),(24,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 58 ⟨0,0,813875,647330⟩ null null (.cut 86 ⟨0,0,805252,669159⟩ null null (.tip 6 [(42,717),(12,79),(24,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(42,86),(12,79),(24,75)]) (.tip 6 [(54,79),(24,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(42,89),(12,653),(24,75)]) (.tip 6 [(54,79),(24,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(54,670),(24,74)]) null (.tip 6 [(24,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(18,145),(54,162),(24,94)]) (.tip 6 [(18,736),(54,162),(24,94)])) null null (.tip 6 [(54,162),(24,94)])) (.cut 749 ⟨747613,0,743222,0⟩ (.cut 756 ⟨0,674197,756981,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(18,730),(54,756),(24,94)]) (.tip 6 [(18,26),(54,731),(24,94)])) (.tip 6 [(18,736),(54,727),(24,94)]) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(18,736),(54,727),(24,94)]) null null (.tip 6 [(54,727),(24,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(42,145),(30,150),(24,93)]) (.tip 6 [(18,145),(54,91),(24,94)]) null null) (.tip 6 [(18,84),(54,752),(24,94)]) null) null))

private theorem valid606166707176 : ProductTree.inspect HighTotal.rows
    ⟨4,9,13,7⟩ 23911433 ⟨800899,820199,833899,844599⟩ t606166707176 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606166707176 : blocked n j g606166707176 :=
  reject hij hj hbad hr g606166707176 Gap606166707176.sample w606166707176 32001827 23911433
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606166707176)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606166707176.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g606166707177 (u : Bool) : Holes := if u then ({0,5,6},{0,6,7}) else ({0,1,6},{0,1,7})

private def w606166707177 (u : Bool) : Plan :=
  if u then ⟨[11,9,6,11,9,3,10,8],[3,3,2,1],[2,0,1,0]⟩
  else ⟨[11,9,6,11,9,3,10,8],[2,0,1,0],[3,3,2,1]⟩

private def t606166707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,589036,809518⟩ null null (.tip 6 [(24,758),(42,183),(12,273)]) (.tip 6 [(24,236),(42,183),(12,207)])) (.tip 6 [(36,758),(18,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 94 ⟨728473,0,0,698440⟩ (.tip 6 [(36,730)]) null null (.tip 6 [(18,730),(18,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813589,647935⟩ null null (.cut 86 ⟨0,0,804995,669416⟩ null null (.tip 6 [(36,717),(12,79),(18,75)]) (.tip 6 [(36,86),(12,79),(18,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(36,89),(12,653),(18,75)]) (.tip 6 [(36,706),(12,79),(18,75)]) null)) null (.tip 6 [(48,670),(18,72)]) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 29 ⟨0,0,727500,717437⟩ null null (.cut 166 ⟨0,0,721745,724102⟩ null null (.tip 6 [(12,145),(54,719),(18,94)]) (.tip 6 [(12,166),(54,162),(18,94)])) (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(18,736),(48,0),(18,94)]) (.tip 6 [(12,4),(54,162),(18,94)]) null)) null null (.cut 72 ⟨769156,0,727681,0⟩ (.tip 6 [(54,162),(18,94)]) null (.tip 6 [(54,162),(18,94)]) null)) (.cut 760 ⟨0,675848,754258,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(18,730),(48,731),(18,94)]) (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(18,730),(48,756),(18,94)]) (.tip 6 [(18,730),(48,756),(18,94)])) null) null (.tip 6 [(18,736),(18,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(12,736),(54,727),(18,94)]) (.tip 6 [(12,672),(54,162),(18,94)]) null) null (.cut 94 ⟨749244,0,0,677669⟩ (.tip 6 [(54,162),(18,94)]) null null (.tip 6 [(48,162),(18,72)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(30,145),(36,744),(18,93)]) (.tip 6 [(30,84),(36,150),(18,93)]) null) (.tip 6 [(18,145),(18,94)]) null null) (.tip 6 [(12,84),(54,752),(18,94)]) null) null))

private theorem valid606166707177 : ProductTree.inspect HighTotal.rows
    ⟨3,9,11,6⟩ 20909479 ⟨800899,820199,833899,844599⟩ t606166707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606166707177 : blocked n j g606166707177 :=
  reject hij hj hbad hr g606166707177 Gap606166707177.sample w606166707177 34001827 20909479
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606166707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606166707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g606166717677 (u : Bool) : Holes := if u then ({0,5,6},{0,1,6}) else ({0,1,6},{1,6,7})

private def w606166717677 (u : Bool) : Plan :=
  if u then ⟨[14,9,7,11,9,3,9,8],[3,2,2,1],[3,0,1,0]⟩
  else ⟨[14,9,7,11,9,3,9,8],[3,0,1,0],[3,2,2,1]⟩

private def t606166717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(36,758),(48,183),(6,273)]) (.tip 6 [(42,758),(18,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(42,730)]) null null (.tip 6 [(24,730),(18,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 58 ⟨0,0,813875,647330⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(42,717),(42,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 88 ⟨0,0,811011,658763⟩ null null (.cut 86 ⟨0,0,807478,666934⟩ null null (.tip 6 [(42,86),(24,79),(18,75)]) (.tip 6 [(42,86),(24,79),(18,75)])) (.tip 6 [(42,88),(24,79),(18,75)])) (.tip 6 [(54,79),(18,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.cut 653 ⟨0,629813,829966,0⟩ null (.tip 6 [(42,89),(24,653),(18,69)]) (.cut 89 ⟨0,0,827973,643343⟩ null null (.tip 6 [(42,706),(24,78),(18,69)]) (.tip 6 [(42,89),(24,653),(18,69)])) null) null (.tip 6 [(42,706),(24,78),(18,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(42,706),(24,78),(18,75)]) (.tip 6 [(54,79),(18,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(54,670),(18,74)]) null (.tip 6 [(18,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(30,145),(54,162),(12,94)]) (.tip 6 [(30,736),(54,162),(12,94)])) null null (.tip 6 [(54,162),(18,94)])) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(42,730),(42,756)]) (.tip 6 [(12,26),(54,731),(18,74)])) null (.tip 6 [(24,736),(54,96),(18,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(24,736),(54,756),(18,94)]) (.tip 6 [(24,736),(54,727),(18,94)]) null) null (.tip 6 [(54,162),(18,94)]) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(30,145),(54,150)]) (.tip 6 [(24,145),(54,91),(18,94)]) null null) (.tip 6 [(24,84),(54,752),(18,94)]) null) null))

private theorem valid606166717677 : ProductTree.inspect HighTotal.rows
    ⟨3,9,14,7⟩ 23917449 ⟨800899,820199,833899,844599⟩ t606166717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed606166717677 : blocked n j g606166717677 :=
  reject hij hj hbad hr g606166717677 Gap606166717677.sample w606166717677 34001827 23917449
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid606166717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Gap606166717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
