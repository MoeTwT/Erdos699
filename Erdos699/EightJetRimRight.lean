module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim70717277
public import Erdos699.EightJetRim6170717677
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

def g70717277 (u : Bool) : Holes := if u then (∅,{0,5,6,7}) else (∅,{0,1,2,7})

private def w70717277 (u : Bool) : Plan :=
  if u then ⟨[29,20,16,21,17,7,12,16],[9,7,5,2],[7,3,0,0]⟩
  else ⟨[29,20,16,21,17,7,12,16],[7,3,0,0],[9,7,5,2]⟩

private def t70717277 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 802 ⟨659000,774378,0,0⟩ (.cut 236 ⟨0,0,588894,809660⟩ null null (.tip 6 [(75,758),(99,183),(21,273)]) (.tip 6 [(75,236),(99,183),(21,207)])) (.tip 6 [(96,758),(42,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(54,736),(42,94)]) (.tip 6 [(54,730),(42,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(96,717),(78,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.cut 76 ⟨707836,0,805742,0⟩ (.tip 6 [(96,86),(36,79),(42,76)]) null (.tip 6 [(96,86),(36,79),(42,75)]) null) (.cut 73 ⟨704112,0,809554,0⟩ (.tip 6 [(96,88),(36,79),(42,73)]) null (.tip 6 [(96,87),(36,79),(42,75)]) null)) (.tip 6 [(120,79),(42,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.cut 706 ⟨0,0,818809,645023⟩ null null (.tip 6 [(96,706)]) (.cut 653 ⟨0,629983,829796,0⟩ null (.tip 6 [(96,89),(36,653),(42,69)]) (.tip 6 [(96,89),(36,653),(42,69)]) null)) null (.tip 6 [(96,706),(36,78),(42,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(96,706),(36,78),(42,75)]) (.tip 6 [(120,79),(42,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(120,670),(42,74)]) null (.tip 6 [(42,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(54,145),(120,91),(42,94)]) (.tip 6 [(54,166),(120,719),(42,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(54,736),(120,16),(42,94)]) (.tip 6 [(54,4),(120,162),(42,94)]) null)) null null (.cut 72 ⟨768355,0,728483,0⟩ (.tip 6 [(120,162),(42,94)]) null (.tip 6 [(120,162),(42,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(54,730),(42,94)]) (.tip 6 [(54,26),(120,731),(42,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(54,730),(42,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730)]) (.tip 6 [(54,25),(120,731)])) null (.tip 6 [(42,94)]) null)) (.cut 730 ⟨0,0,760629,697386⟩ null null (.tip 6 [(54,730),(120,756),(42,94)]) (.tip 6 [(54,730),(120,756),(42,94)])) null) null) null (.tip 6 [(54,736),(42,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(120,727),(42,94)]) (.tip 6 [(54,672),(120,162),(42,94)]) null) null (.cut 94 ⟨746998,0,0,679915⟩ (.tip 6 [(120,162),(42,94)]) null null (.tip 6 [(120,162),(42,72)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(96,145),(78,744),(42,93)]) (.tip 6 [(96,84),(78,150),(42,93)]) null) (.tip 6 [(54,145),(42,94)]) null null) (.tip 6 [(54,84),(120,752),(42,94)]) null) null))

private theorem valid70717277 : ProductTree.inspect HighTotal.rows
    ⟨7,20,29,16⟩ 51906727 ⟨800899,820199,833899,844599⟩ t70717277 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed70717277 : blocked n j g70717277 :=
  reject hij hj hbad hr g70717277 Rim70717277.sample w70717277 53001827 51906727
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid70717277)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim70717277.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g6170717677 (u : Bool) : Holes := if u then ({5},{0,1,6,7}) else ({1},{0,1,6,7})

private def w6170717677 (u : Bool) : Plan :=
  if u then ⟨[21,16,12,18,15,5,12,15],[6,3,3,1],[5,0,2,0]⟩
  else ⟨[21,16,12,18,15,5,12,15],[5,0,2,0],[6,3,3,1]⟩

private def t6170717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,588456,810098⟩ null null (.tip 6 [(51,758),(75,183),(21,273)]) (.tip 6 [(51,236),(75,183),(21,207)])) (.tip 6 [(72,758),(30,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(72,730)]) null null (.tip 6 [(42,730),(30,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,804649,669762⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(72,717),(54,670)]) (.tip 6 [(72,86),(24,79),(30,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(72,86),(24,79),(30,75)]) (.tip 6 [(96,79),(30,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨694895,0,827858,0⟩ (.tip 6 [(72,89),(54,653)]) null (.tip 6 [(72,706),(24,78),(30,75)]) null) (.tip 6 [(72,706),(24,79),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(96,670),(30,74)]) null (.tip 6 [(30,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(42,145),(84,91),(30,94)]) (.tip 6 [(30,166),(96,719),(30,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.tip 6 [(42,736),(84,17),(30,94)]) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(30,4),(96,0),(30,94)]) (.tip 6 [(96,719),(30,94)]) null) null)) null null (.cut 72 ⟨768268,0,728569,0⟩ (.tip 6 [(96,162),(30,94)]) null (.tip 6 [(96,162),(30,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(42,730),(30,94)]) (.tip 6 [(42,730),(30,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(96,731),(30,74)]) null (.tip 6 [(30,94)]) null)) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(42,730),(84,756),(30,94)]) (.tip 6 [(30,736),(96,756),(30,94)]) null) null) null (.tip 6 [(42,736),(30,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(30,736),(96,727),(30,94)]) (.tip 6 [(30,672),(96,162),(30,94)]) null) null (.cut 94 ⟨746205,0,0,680708⟩ (.tip 6 [(96,162),(30,94)]) null null (.tip 6 [(96,162),(30,72)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(60,145),(66,744),(30,93)]) (.tip 6 [(60,145),(66,150),(30,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(72,145),(30,9)]) null null (.tip 6 [(30,94)])) null null) (.tip 6 [(30,84),(96,752),(30,94)]) null) null))

private theorem valid6170717677 : ProductTree.inspect HighTotal.rows
    ⟨5,16,21,12⟩ 38880993 ⟨800899,820199,833899,844599⟩ t6170717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed6170717677 : blocked n j g6170717677 :=
  reject hij hj hbad hr g6170717677 Rim6170717677.sample w6170717677 55001827 38880993
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid6170717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim6170717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
