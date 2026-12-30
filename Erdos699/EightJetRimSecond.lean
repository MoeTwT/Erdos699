module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim206070717677
public import Erdos699.EightJetRim216070717677
public import Erdos699.EightJetRim226070717677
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

def g206070717677 (u : Bool) : TripleHoles := if u then ({2},{6},{0,1,6,7}) else ({0},{0},{0,1,6,7})

private def w206070717677 (u : Bool) : Plan :=
  if u then ⟨[15,12,12,15,12,4,10,13],[4,2,0,0],[1,2,2,0]⟩
  else ⟨[15,12,12,15,12,4,10,13],[1,2,2,0],[4,2,0,0]⟩

private def t206070717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 747 ⟨0,0,582699,812647⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,573982,830483⟩ null null (.cut 226 ⟨0,812546,566839,0⟩ null (.cut 129 ⟨610531,774990,0,838870⟩ (.cut 712 ⟨0,0,569543,840007⟩ null null (.tip 6 [(48,158),(42,224),(24,249)]) (.tip 6 [(48,133),(42,224),(24,249)])) (.tip 6 [(72,233)]) null (.cut 132 ⟨0,0,571259,835466⟩ null null (.tip 6 [(48,133),(42,224),(24,218)]) (.tip 6 [(72,132),(18,224)]))) (.cut 251 ⟨606267,809762,0,838401⟩ (.tip 6 [(42,135),(48,81),(24,194)]) (.tip 6 [(48,135),(24,127)]) null (.cut 81 ⟨0,817798,564917,0⟩ null (.tip 6 [(48,81),(24,218)]) (.tip 6 [(48,81),(24,218)]) null)) null) (.cut 224 ⟨0,811212,569041,0⟩ null (.cut 745 ⟨0,0,578999,820948⟩ null null (.tip 6 [(48,172),(42,148),(24,213)]) (.tip 6 [(72,746),(18,148)])) (.tip 6 [(72,229)]) null)) (.cut 172 ⟨0,0,573982,830483⟩ null null (.cut 485 ⟨658000,789539,0,0⟩ (.tip 6 [(48,233),(24,127)]) (.tip 6 [(72,233),(24,93)]) null null) (.cut 485 ⟨658000,789539,0,0⟩ (.tip 6 [(72,172)]) (.tip 6 [(72,172),(24,93)]) null null)) null (.cut 196 ⟨633604,804025,0,808076⟩ (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(48,746),(42,148),(24,199)]) (.tip 6 [(72,229)]) null) (.cut 488 ⟨655719,797577,0,0⟩ (.tip 6 [(48,746),(24,199)]) (.tip 6 [(72,746),(24,93)]) null null) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(48,148),(24,93)]) (.tip 6 [(48,229),(24,207)]) null))) (.cut 725 ⟨0,801142,585606,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.cut 236 ⟨0,0,591134,807420⟩ null null (.tip 6 [(72,236),(18,170),(24,93)]) (.tip 6 [(72,236),(18,170),(24,93)])) (.tip 6 [(72,164),(18,170),(24,93)])) (.cut 483 ⟨654188,805988,0,0⟩ (.cut 148 ⟨0,810721,578023,0⟩ null (.tip 6 [(48,747),(42,175),(24,207)]) (.tip 6 [(48,183),(24,207)]) null) (.tip 6 [(72,747),(18,725),(24,93)]) null null) null)) (.tip 6 [(48,758),(24,94)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(48,736),(24,94)]) (.tip 6 [(48,730),(24,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 86 ⟨0,0,802174,672237⟩ null null (.tip 6 [(72,717),(18,75)]) (.tip 6 [(72,86),(18,75)])) (.tip 6 [(72,89),(18,75)])) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(66,670),(24,74)]) null (.tip 6 [(24,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(72,145),(18,91)]) (.tip 6 [(48,145),(24,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(48,166),(42,719),(24,94)]) (.tip 6 [(18,28),(72,719),(24,94)])) (.tip 6 [(18,29),(72,719),(24,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(18,166),(72,719)]) (.tip 6 [(48,166),(24,94)]) null null) null) (.cut 0 ⟨0,698121,730500,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(18,30),(72,16),(24,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(48,736),(24,94)]) (.tip 6 [(72,16),(24,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(42,30),(48,15),(24,34)]) (.tip 6 [(18,30),(72,15),(24,94)]) null null) (.tip 6 [(72,719),(24,94)]) null) null))) null null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(72,162),(24,94)]) null null (.tip 6 [(66,162),(24,72)]))) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(48,730),(42,731),(24,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(48,730),(24,94)]) (.tip 6 [(48,730),(42,731),(24,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(48,730),(42,756),(24,94)]) (.tip 6 [(18,736),(72,756),(24,94)]) null) null) null) null (.tip 6 [(48,736),(24,94)]) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(18,736),(72,727),(24,94)]) (.tip 6 [(18,672),(72,162),(24,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(72,727),(24,94)]) null (.tip 6 [(72,162),(24,94)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(42,145),(48,744),(24,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(72,145),(24,93)]) (.tip 6 [(48,91),(24,93)])) null null) (.cut 77 ⟨0,732891,691294,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(18,145),(72,77)]) (.tip 6 [(72,145),(24,93)]) null null) (.tip 6 [(42,84),(48,150),(24,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(72,145),(24,9)]) null null (.tip 6 [(24,94)])) null null) (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(18,84),(72,752)]) (.tip 6 [(42,84),(48,705),(24,93)]) null null) null) null))

private theorem valid206070717677 : ProductTree.inspect HighTotal.rows
    ⟨4,12,15,12⟩ 30871221 ⟨800899,820199,833899,844599⟩ t206070717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed206070717677 : blockedThree 2 n j g206070717677 :=
  rejectThree hij hj hbad hr 2 g206070717677 Rim206070717677.sample w206070717677 51001827 30871221
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid206070717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim206070717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g216070717677 (u : Bool) : TripleHoles := if u then ({1},{6},{0,1,6,7}) else ({1},{0},{0,1,6,7})

private def w216070717677 (u : Bool) : Plan :=
  if u then ⟨[19,11,13,13,11,4,8,11],[5,0,2,0],[4,0,2,0]⟩
  else ⟨[19,11,13,13,11,4,8,11],[4,0,2,0],[5,0,2,0]⟩

private def t216070717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(63,118),(51,183),(15,273)]) (.tip 6 [(63,236),(51,183),(15,207)])) (.tip 6 [(78,758),(24,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(54,145),(60,91),(24,94)]) (.tip 6 [(48,166),(66,719),(24,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(54,4),(24,94)]) (.tip 6 [(54,736),(60,17),(24,94)])) (.tip 6 [(48,4),(66,162),(24,94)]) null)) null null (.tip 6 [(66,162),(24,94)])) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 74 ⟨724873,0,774907,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 [(78,730)]) (.cut 717 ⟨0,0,788641,679598⟩ null null (.tip 6 [(78,717),(12,670),(24,74)]) (.tip 6 [(78,717),(12,670),(24,74)]))) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 86 ⟨0,0,805358,669053⟩ null null (.tip 6 [(78,86),(12,79),(24,76)]) (.tip 6 [(78,86),(12,79),(24,76)])) null (.tip 6 [(66,79),(24,75)]) null) (.cut 73 ⟨704298,0,809368,0⟩ (.cut 88 ⟨0,0,811011,658763⟩ null null (.tip 6 [(78,87),(12,79),(24,73)]) (.tip 6 [(78,88),(12,79),(24,73)])) null (.cut 76 ⟨707803,0,805775,0⟩ (.tip 6 [(78,87),(12,79),(24,76)]) null (.tip 6 [(66,79),(24,75)]) null) null)) (.tip 6 [(66,79),(24,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.cut 706 ⟨0,0,818809,645023⟩ null null (.tip 6 [(78,706)]) (.cut 653 ⟨0,629565,830214,0⟩ null (.tip 6 [(78,89),(12,653),(24,69)]) (.tip 6 [(78,89),(12,653),(24,69)]) null)) null (.tip 6 [(78,706),(12,78),(24,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(78,706),(12,78),(24,75)]) (.tip 6 [(66,79),(24,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(78,730),(24,74)]) null (.tip 6 [(54,736),(24,94)]) null) null) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(54,730),(24,94)]) (.tip 6 [(48,26),(66,731),(24,94)])) (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(48,730),(66,756),(24,94)]) (.tip 6 [(48,736),(66,756),(24,94)]) null) (.tip 6 [(48,730),(66,756),(24,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(78,730)]) (.tip 6 [(48,25),(66,731)])) null (.tip 6 [(24,94)]) null) (.tip 6 [(66,756),(24,94)]) null)) null) null (.tip 6 [(54,736),(24,94)]) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(48,736),(66,727),(24,94)]) (.tip 6 [(66,162),(24,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(66,727),(24,94)]) null (.tip 6 [(66,162),(24,94)]) null)) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(72,145),(42,744),(24,93)]) (.tip 6 [(72,145),(42,150),(24,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(78,145),(24,9)]) null null (.tip 6 [(24,94)])) null null) (.tip 6 [(48,84),(66,752),(24,94)]) null) null))

private theorem valid216070717677 : ProductTree.inspect HighTotal.rows
    ⟨4,11,19,13⟩ 33893247 ⟨800899,820199,833899,844599⟩ t216070717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed216070717677 : blockedThree 2 n j g216070717677 :=
  rejectThree hij hj hbad hr 2 g216070717677 Rim216070717677.sample w216070717677 43001827 33893247
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid216070717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim216070717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g226070717677 (u : Bool) : TripleHoles := if u then ({0},{6},{0,1,6,7}) else ({2},{0},{0,1,6,7})

private def w226070717677 (u : Bool) : Plan :=
  if u then ⟨[21,14,14,18,14,5,11,15],[3,2,2,0],[4,2,0,0]⟩
  else ⟨[21,14,14,18,14,5,11,15],[4,2,0,0],[3,2,2,0]⟩

private def t226070717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 492 ⟨662000,759645,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(63,118),(63,183),(21,273)]) (.tip 6 [(63,236),(63,183),(21,207)])) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(84,758),(30,93)]) (.tip 6 [(54,758),(30,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(54,736),(30,94)]) (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(84,730),(30,62)]) null (.tip 6 [(54,736),(30,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(84,717),(42,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(84,86),(12,79),(30,75)]) (.cut 73 ⟨704069,0,809597,0⟩ (.tip 6 [(84,88),(12,79),(30,73)]) null (.tip 6 [(84,87),(12,79),(30,75)]) null)) (.tip 6 [(84,79),(30,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(84,89),(42,653)]) null (.tip 6 [(84,706),(12,78),(30,75)]) null) (.tip 6 [(84,706),(12,79),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(84,670),(30,74)]) null (.tip 6 [(30,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(54,145),(72,91),(30,94)]) (.tip 6 [(42,166),(84,719),(30,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(54,4),(30,94)]) (.tip 6 [(54,736),(72,17),(30,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(84,719),(30,94)]) (.tip 6 [(42,31),(84,0),(30,94)])) (.tip 6 [(84,719),(30,94)]) null) null)) null null (.cut 72 ⟨768268,0,728569,0⟩ (.tip 6 [(84,162),(30,94)]) null (.tip 6 [(84,162),(30,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(54,730),(30,94)]) (.tip 6 [(42,25),(84,731),(30,94)])) (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 96 ⟨0,674546,756047,0⟩ null (.tip 6 [(42,736),(84,756),(30,94)]) (.tip 6 [(42,736),(84,756),(30,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(54,730),(72,756),(30,94)]) (.tip 6 [(84,756),(30,94)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(84,730)]) (.tip 6 [(42,26),(84,731)])) null (.tip 6 [(30,94)]) null) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(84,756)]) null (.tip 6 [(84,756),(30,94)]) null) null)) null) null (.tip 6 [(54,736),(30,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(84,727),(30,94)]) null null (.tip 6 [(84,727),(30,94)])) (.tip 6 [(42,672),(84,162),(30,94)]) null) null (.cut 94 ⟨743806,0,0,683107⟩ (.tip 6 [(84,162),(30,94)]) null null (.tip 6 [(84,162),(30,94)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(72,145),(54,744),(30,93)]) (.tip 6 [(72,145),(54,150),(30,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(84,145),(30,9)]) null null (.tip 6 [(30,94)])) null null) (.tip 6 [(42,84),(84,752),(30,94)]) null) null))

private theorem valid226070717677 : ProductTree.inspect HighTotal.rows
    ⟨5,14,21,14⟩ 38863027 ⟨800899,820199,833899,844599⟩ t226070717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed226070717677 : blockedThree 2 n j g226070717677 :=
  rejectThree hij hj hbad hr 2 g226070717677 Rim226070717677.sample w226070717677 60001827 38863027
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid226070717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim226070717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
