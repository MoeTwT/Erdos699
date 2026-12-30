module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow21516066707177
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

private def wNarrow21516066707177 (u : Bool) : Plan :=
  if u then ⟨[27, 18, 19, 21, 17, 8, 14, 14],[8, 5, 5, 2],[6, 0, 3, 0]⟩
  else ⟨[27, 18, 19, 21, 17, 8, 14, 14],[6, 0, 3, 0],[8, 5, 5, 2]⟩

private def tNarrow21516066707177 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584452,810894⟩ null null (.tip 6 [(84,118),(78,183),(30,273)]) (.tip 6 [(84,236),(78,183),(30,207)])) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(114,758),(48,93)]) (.tip 6 [(66,758),(48,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(96,91),(48,94)]) (.tip 6 [(54,166),(108,719),(48,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(66,4),(48,94)]) (.tip 6 [(66,736),(96,17),(48,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(54,4),(108,162)]) (.tip 6 [(54,4),(108,0),(48,94)]) null null) null)) null null (.cut 72 ⟨769470,0,727367,0⟩ (.tip 6 [(108,162),(48,94)]) null (.tip 6 [(108,162),(48,94)]) null)) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 [(114,730)]) (.tip 6 [(114,717),(48,670)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(114,86),(48,75)]) (.tip 6 [(108,79),(48,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696035,0,826718,0⟩ (.tip 6 [(114,89),(48,653)]) null (.tip 6 [(114,706),(48,75)]) null) (.tip 6 [(114,706),(48,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,730),(48,74)]) null (.tip 6 [(66,736),(48,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(48,94)]) (.tip 6 [(54,25),(108,731),(48,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(96,756),(48,94)]) (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(114,730),(48,756)]) (.tip 6 [(54,25),(108,756)]))) null (.tip 6 [(54,736),(108,96),(48,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(54,736),(108,756),(48,94)]) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(108,19),(48,94)]) (.tip 6 [(108,162),(48,94)]) null) null) null) null (.cut 94 ⟨746470,0,0,680442⟩ (.tip 6 [(108,162),(48,94)]) null null (.tip 6 [(108,162),(48,72)])) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(102,145),(60,744),(48,93)]) (.tip 6 [(102,145),(60,150),(48,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(114,145),(48,9)]) null null (.tip 6 [(48,94)])) null null) (.tip 6 [(54,84),(108,752),(48,94)]) null) null))

private theorem validNarrow21516066707177 : ProductTree.inspect HighTotal.rows
    ⟨8,18,27,19⟩ 51868735 ⟨800899,820199,833899,844599⟩ tNarrow21516066707177 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow21516066707177 : blockedFour n j gNarrow21516066707177 :=
  rejectFour hij hj hbad hr gNarrow21516066707177 Narrow21516066707177.sample wNarrow21516066707177 57001827 51868735
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow21516066707177)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow21516066707177.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
