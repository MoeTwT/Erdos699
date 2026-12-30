module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206065707177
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

private def wNarrow206065707177 (u : Bool) : Plan :=
  if u then ⟨[25, 19, 18, 20, 16, 6, 14, 13],[7, 4, 1, 0],[4, 4, 3, 0]⟩
  else ⟨[25, 19, 18, 20, 16, 6, 14, 13],[4, 4, 3, 0],[7, 4, 1, 0]⟩

private def tNarrow206065707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584133,811213⟩ null null (.cut 208 ⟨623778,793336,0,823733⟩ (.cut 172 ⟨0,0,573982,830483⟩ null null (.tip 6 [(72,233),(78,229),(36,273)]) (.tip 6 [(36,172),(114,183)])) (.tip 6 [(108,118),(36,114)]) null (.tip 6 [(72,746),(78,183),(36,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(108,236),(42,170),(36,114)]) (.tip 6 [(72,236),(78,183),(36,207)]) null)) (.cut 747 ⟨0,0,584133,811213⟩ null null (.tip 6 [(108,118),(36,93)]) (.tip 6 [(108,236),(36,93)])) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(72,736),(36,94)]) (.tip 6 [(72,730),(36,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 86 ⟨0,0,802776,671635⟩ null null (.tip 6 [(108,717),(6,79),(36,75)]) (.tip 6 [(108,86),(6,79),(36,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(108,89),(6,653),(36,75)]) (.tip 6 [(108,706),(6,79),(36,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,670),(36,74)]) null (.tip 6 [(36,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(72,145),(78,91),(36,94)]) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(36,166),(114,719)]) (.tip 6 [(72,166),(78,719),(36,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(72,4),(36,94)]) (.tip 6 [(72,736),(78,17),(36,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(36,4),(114,719),(36,94)]) (.tip 6 [(36,31),(114,0),(36,94)])) (.tip 6 [(114,719),(36,94)]) null) null)) null null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(114,162),(36,94)]) null null (.tip 6 [(114,162),(36,72)]))) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(72,730),(78,731),(36,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(72,730),(36,94)]) (.tip 6 [(72,730),(78,731),(36,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(72,730),(78,756),(36,94)]) (.tip 6 [(36,736),(114,756),(36,94)]) null) null) null) null (.tip 6 [(72,736),(36,94)]) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(36,736),(114,727),(36,94)]) (.tip 6 [(36,672),(114,162),(36,94)]) null) null null (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(114,727),(36,72)]) (.tip 6 [(114,162),(36,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(72,145),(78,744),(36,732)]) (.tip 6 [(108,145),(42,91),(36,93)]) null null) (.cut 77 ⟨0,732544,691641,0⟩ null (.tip 6 [(72,145),(78,77),(36,93)]) (.tip 6 [(72,84),(78,150),(36,93)]) null) null) (.cut 94 ⟨724902,0,0,702011⟩ (.tip 6 [(108,145),(36,9)]) null null (.tip 6 [(36,94)])) null null) (.tip 6 [(36,84),(114,752),(36,94)]) null) null))

private theorem validNarrow206065707177 : ProductTree.inspect HighTotal.rows
    ⟨6,19,25,18⟩ 48882817 ⟨800899,820199,833899,844599⟩ tNarrow206065707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206065707177 : blockedThree 2 n j gNarrow206065707177 :=
  rejectThree hij hj hbad hr 2 gNarrow206065707177 Narrow206065707177.sample wNarrow206065707177 59001827 48882817
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206065707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206065707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
