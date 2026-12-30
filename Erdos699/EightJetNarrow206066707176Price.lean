module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206066707176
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

private def wNarrow206066707176 (u : Bool) : Plan :=
  if u then ⟨[26, 19, 17, 21, 17, 6, 14, 14],[8, 4, 2, 1],[4, 4, 3, 0]⟩
  else ⟨[26, 19, 17, 21, 17, 6, 14, 14],[4, 4, 3, 0],[8, 4, 2, 1]⟩

private def tNarrow206066707176 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574737,829728⟩ null null (.tip 6 [(66,233),(78,183),(36,273)]) (.tip 6 [(66,758),(78,183),(36,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(102,236),(54,170),(36,482)]) (.tip 6 [(66,236),(78,183),(36,207)]) null)) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(102,758),(36,93)]) (.tip 6 [(66,758),(36,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(66,736),(36,94)]) (.tip 6 [(66,730),(36,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(102,717),(54,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 86 ⟨0,0,808107,666304⟩ null null (.tip 6 [(102,86),(18,79),(36,75)]) (.tip 6 [(102,88),(18,79),(36,75)])) (.tip 6 [(114,79),(36,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨694744,0,828009,0⟩ (.tip 6 [(102,89),(54,653)]) null (.tip 6 [(102,706),(18,78),(36,75)]) null) (.tip 6 [(102,706),(18,79),(36,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,670),(36,74)]) null (.tip 6 [(36,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(90,91),(36,94)]) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(42,166),(114,719)]) (.tip 6 [(66,166),(90,719),(36,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(66,4),(36,94)]) (.tip 6 [(66,736),(90,17),(36,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(42,4),(114,719),(36,94)]) (.tip 6 [(42,31),(114,0),(36,94)])) (.tip 6 [(114,719),(36,94)]) null) null)) null null (.cut 72 ⟨768074,0,728763,0⟩ (.tip 6 [(114,162),(36,94)]) null (.tip 6 [(114,162),(36,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(36,94)]) (.tip 6 [(42,25),(114,731),(36,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(36,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(102,730)]) (.tip 6 [(42,25),(114,731)])) null (.tip 6 [(36,94)]) null)) (.cut 730 ⟨0,0,760251,697764⟩ null null (.cut 96 ⟨0,674444,756149,0⟩ null (.tip 6 [(66,730),(90,756),(36,94)]) (.tip 6 [(42,736),(114,756),(36,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(66,730),(90,756),(36,94)]) (.tip 6 [(114,756),(36,94)]) null)) null) null) null (.tip 6 [(66,736),(36,94)]) null) (.cut 94 ⟨743629,0,0,683284⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(42,736),(114,727),(36,94)]) (.tip 6 [(42,672),(114,162),(36,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(114,727),(36,94)]) null (.tip 6 [(114,162),(36,94)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(78,145),(78,744),(36,93)]) (.cut 77 ⟨0,732280,691905,0⟩ null (.tip 6 [(78,145),(78,77),(36,93)]) (.tip 6 [(78,84),(78,150),(36,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(102,145),(36,9)]) null null (.tip 6 [(36,94)])) null null) (.tip 6 [(42,84),(114,752),(36,94)]) null) null))

private theorem validNarrow206066707176 : ProductTree.inspect HighTotal.rows
    ⟨6,19,26,17⟩ 48882781 ⟨800899,820199,833899,844599⟩ tNarrow206066707176 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206066707176 : blockedThree 2 n j gNarrow206066707176 :=
  rejectThree hij hj hbad hr 2 gNarrow206066707176 Narrow206066707176.sample wNarrow206066707176 59001827 48882781
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206066707176)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206066707176.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
