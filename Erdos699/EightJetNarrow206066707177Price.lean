module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206066707177
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # An exclusion on rows two, six and seven -/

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

private def wNarrow206066707177 (u : Bool) : Plan :=
  if u then ⟨[23, 17, 16, 21, 17, 5, 16, 15],[4, 5, 0, 0],[1, 2, 2, 0]⟩
  else ⟨[23, 17, 16, 21, 17, 5, 16, 15],[1, 2, 2, 0],[4, 5, 0, 0]⟩

private def tNarrow206066707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 202 ⟨620752,787100,0,827774⟩ (.cut 172 ⟨0,0,574370,830095⟩ null null (.tip 6 [(66,233),(72,229),(30,273)]) (.tip 6 [(36,758),(102,183)])) (.tip 6 [(96,118),(30,302)]) null (.tip 6 [(66,758),(72,183),(30,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(96,236),(42,170),(30,302)]) (.tip 6 [(66,236),(72,183),(30,207)]) null)) (.tip 6 [(96,758),(30,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(66,736),(30,94)]) (.tip 6 [(66,730),(30,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803520,670891⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(96,717),(42,670)]) (.tip 6 [(6,86),(102,79),(30,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(96,86),(12,79),(30,75)]) (.tip 6 [(102,79),(30,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(96,89),(12,653),(30,75)]) (.tip 6 [(96,706),(12,79),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(102,670),(30,74)]) null (.tip 6 [(30,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(72,91),(30,94)]) (.cut 110 ⟨0,701452,721496,0⟩ null (.tip 6 [(66,166),(72,719),(30,94)]) (.tip 6 [(102,719),(30,94)]) null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(66,4),(30,94)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(96,736),(42,17)]) null null (.tip 6 [(102,17),(30,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(36,4),(102,719),(30,94)]) (.tip 6 [(36,31),(102,0),(30,94)])) (.tip 6 [(102,719),(30,94)]) null) null)) null null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(102,162),(30,94)]) null null (.tip 6 [(102,162),(30,72)]))) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(30,94)]) (.tip 6 [(36,25),(102,731),(30,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(30,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(96,730),(42,731)]) null (.tip 6 [(30,94)]) null)) (.cut 730 ⟨0,0,760110,697905⟩ null null (.cut 96 ⟨0,674552,756041,0⟩ null (.tip 6 [(36,730),(102,756),(30,94)]) (.tip 6 [(36,736),(102,756),(30,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(66,730),(72,756),(30,94)]) (.tip 6 [(102,756),(30,94)]) null)) null) null) null (.tip 6 [(66,736),(30,94)]) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(36,736),(102,727),(30,94)]) (.tip 6 [(36,672),(102,162),(30,94)]) null) null null (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(102,727),(30,72)]) (.tip 6 [(102,162),(30,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(66,145),(72,744),(30,732)]) (.tip 6 [(96,145),(42,91),(30,93)]) null null) (.cut 77 ⟨0,732357,691829,0⟩ null (.tip 6 [(66,145),(72,77),(30,93)]) (.tip 6 [(66,84),(72,150),(30,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(96,145),(30,9)]) null null (.tip 6 [(30,94)])) null null) (.tip 6 [(36,84),(102,752),(30,94)]) null) null))

private theorem validNarrow206066707177 : ProductTree.inspect HighTotal.rows
    ⟨5,17,23,16⟩ 43836845 ⟨800899,820199,833899,844599⟩ tNarrow206066707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206066707177 : blockedThree 2 n j gNarrow206066707177 :=
  rejectThree hij hj hbad hr 2 gNarrow206066707177 Narrow206066707177.sample wNarrow206066707177 72001827 43836845
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206066707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206066707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
