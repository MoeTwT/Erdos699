module

public import Erdos699.EightJetRimRules
public import Erdos699.EightJetRim6070717677
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Excluding the missing endpoint in row six -/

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

def g6070717677 (u : Bool) : Holes := if u then ({6},{0,1,6,7}) else ({0},{0,1,6,7})

private def w6070717677 (u : Bool) : Plan :=
  if u then ⟨[31,24,17,30,24,7,19,25],[7,3,3,0],[4,2,2,0]⟩
  else ⟨[31,24,17,30,24,7,19,25],[4,2,2,0],[7,3,3,0]⟩

private def t6070717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,588969,809585⟩ null null (.tip 6 [(72,758),(114,183),(30,273)]) (.tip 6 [(72,236),(114,183),(30,207)])) (.tip 6 [(102,758),(42,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(60,736),(42,94)]) (.tip 6 [(60,730),(42,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813518,648006⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(102,717),(84,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(102,86),(42,79),(42,75)]) (.cut 73 ⟨703855,0,809811,0⟩ (.tip 6 [(102,88),(42,79),(42,73)]) null (.tip 6 [(102,87),(42,79),(42,75)]) null)) (.tip 6 [(144,79),(42,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.cut 653 ⟨0,630266,829513,0⟩ null (.tip 6 [(102,89),(42,653),(42,69)]) (.tip 6 [(102,89),(42,653),(42,69)]) null) null (.tip 6 [(102,706),(42,78),(42,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(102,706),(42,78),(42,75)]) (.tip 6 [(144,79),(42,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(144,670),(42,74)]) null (.tip 6 [(42,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(126,91),(42,94)]) (.tip 6 [(42,166),(144,719),(42,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(60,4),(42,94)]) (.tip 6 [(60,736),(126,17),(42,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(42,4),(144,0),(42,94)]) (.tip 6 [(144,719),(42,94)]) null) null)) null null (.cut 72 ⟨767941,0,728896,0⟩ (.tip 6 [(144,162),(42,94)]) null (.tip 6 [(144,162),(42,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(60,730),(42,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(102,730)]) null (.tip 6 [(42,94)]) null)) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 731 ⟨0,661994,771777,0⟩ null (.tip 6 [(144,731),(42,74)]) (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 []) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 []) (.tip 6 [(144,731)]))) null) null (.tip 6 [(42,94)]) null)) (.cut 730 ⟨0,0,760642,697373⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(60,730),(126,756),(42,94)]) (.tip 6 [(42,736),(144,756),(42,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(60,730),(126,756),(42,94)]) (.tip 6 [(144,756),(42,94)]) null)) null) null (.tip 6 [(60,736),(42,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(144,727),(42,94)]) null null (.tip 6 [(144,727),(42,94)])) (.tip 6 [(42,672),(144,162),(42,94)]) null) null (.cut 94 ⟨746015,0,0,680898⟩ (.tip 6 [(144,162),(42,94)]) null null (.tip 6 [(144,162),(42,72)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(84,145),(102,744),(42,93)]) (.cut 77 ⟨0,732669,691516,0⟩ null (.tip 6 [(84,145),(102,77),(42,93)]) (.tip 6 [(84,84),(102,150),(42,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(102,145),(42,9)]) null null (.tip 6 [(42,94)])) null null) (.tip 6 [(42,84),(144,752),(42,94)]) null) null))

private theorem valid6070717677 : ProductTree.inspect HighTotal.rows
    ⟨7,24,31,17⟩ 56798361 ⟨800899,820199,833899,844599⟩ t6070717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed6070717677 : blocked n j g6070717677 :=
  reject hij hj hbad hr g6070717677 Rim6070717677.sample w6070717677 99001827 56798361
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid6070717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim6070717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
