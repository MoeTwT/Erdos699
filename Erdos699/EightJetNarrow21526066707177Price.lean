module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow21526066707177
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # An exclusion on rows two, five, six and seven -/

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

private def wNarrow21526066707177 (u : Bool) : Plan :=
  if u then ⟨[30, 21, 20, 24, 19, 8, 16, 16],[7, 5, 4, 0],[6, 2, 2, 0]⟩
  else ⟨[30, 21, 20, 24, 19, 8, 16, 16],[6, 2, 2, 0],[7, 5, 4, 0]⟩

private def tNarrow21526066707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(87,118),(93,183),(33,273)]) (.tip 6 [(87,236),(93,183),(33,207)])) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(120,758),(48,93)]) (.tip 6 [(72,758),(48,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(72,736),(48,94)]) (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(120,730),(48,62)]) null (.tip 6 [(72,736),(48,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(120,717),(60,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 86 ⟨0,0,808107,666304⟩ null null (.tip 6 [(120,86),(12,79),(48,75)]) (.tip 6 [(120,88),(12,79),(48,75)])) (.tip 6 [(126,79),(48,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨695468,0,827285,0⟩ (.tip 6 [(120,89),(60,653)]) null (.tip 6 [(120,706),(12,78),(48,75)]) null) (.tip 6 [(120,706),(12,79),(48,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(126,670),(48,74)]) null (.tip 6 [(48,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(72,145),(108,91),(48,94)]) (.tip 6 [(54,166),(126,719),(48,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(72,4),(48,94)]) (.tip 6 [(72,736),(108,17),(48,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(54,4),(126,162)]) (.tip 6 [(54,4),(126,0),(48,94)]) null null) null)) null null (.cut 72 ⟨769004,0,727833,0⟩ (.tip 6 [(126,162),(48,94)]) null (.tip 6 [(126,162),(48,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(72,730),(48,94)]) (.tip 6 [(54,25),(126,731),(48,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(72,730),(48,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(120,730),(60,731)]) null (.tip 6 [(48,94)]) null)) (.cut 730 ⟨0,0,760207,697808⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(72,730),(108,756),(48,94)]) (.tip 6 [(54,736),(126,756),(48,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(72,730),(108,756),(48,94)]) (.tip 6 [(126,756),(48,94)]) null)) null) null) null (.tip 6 [(72,736),(48,94)]) null) (.cut 94 ⟨745554,0,0,681359⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(126,727),(48,94)]) (.tip 6 [(54,672),(126,162),(48,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(126,727),(48,94)]) null (.tip 6 [(126,162),(48,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(102,145),(78,744),(48,93)]) (.tip 6 [(102,145),(78,150),(48,93)]) null) (.cut 94 ⟨724902,0,0,702011⟩ (.tip 6 [(120,145),(48,9)]) null null (.tip 6 [(48,94)])) null null) (.tip 6 [(54,84),(126,752),(48,94)]) null) null))

private theorem validNarrow21526066707177 : ProductTree.inspect HighTotal.rows
    ⟨8,21,30,20⟩ 56854581 ⟨800899,820199,833899,844599⟩ tNarrow21526066707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow21526066707177 : blockedFour n j gNarrow21526066707177 :=
  rejectFour hij hj hbad hr gNarrow21526066707177 Narrow21526066707177.sample wNarrow21526066707177 71001827 56854581
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow21526066707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow21526066707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
