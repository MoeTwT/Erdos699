module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow216066707176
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

private def wNarrow216066707176 (u : Bool) : Plan :=
  if u then ⟨[21, 13, 15, 16, 12, 5, 10, 11],[6, 1, 3, 1],[5, 1, 3, 0]⟩
  else ⟨[21, 13, 15, 16, 12, 5, 10, 11],[5, 1, 3, 0],[6, 1, 3, 1]⟩

private def tNarrow216066707176 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584244,811102⟩ null null (.tip 6 [(69,118),(57,183),(21,273)]) (.tip 6 [(69,236),(57,183),(21,207)])) (.tip 6 [(90,758),(30,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(60,145),(66,91),(30,94)]) (.tip 6 [(48,166),(78,719),(30,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(60,4),(30,94)]) (.tip 6 [(60,736),(66,17),(30,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,4),(78,162)]) (.tip 6 [(48,4),(78,0),(30,94)]) null null) null)) null null (.tip 6 [(78,162),(30,94)])) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 74 ⟨724872,0,774907,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 [(90,730)]) (.tip 6 [(90,717),(6,670),(30,61)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(90,86),(6,79),(30,75)]) (.cut 76 ⟨706331,0,807247,0⟩ (.tip 6 [(90,88),(6,79),(30,73)]) null (.tip 6 [(78,79),(30,75)]) null)) (.tip 6 [(78,79),(30,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(90,89),(36,653)]) null (.tip 6 [(90,706),(6,78),(30,75)]) null) (.tip 6 [(90,706),(6,79),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(90,730),(30,74)]) null (.tip 6 [(60,736),(30,94)]) null) null) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(60,730),(30,94)]) (.tip 6 [(48,25),(78,731),(30,94)])) (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(48,730),(78,756),(30,94)]) (.tip 6 [(48,736),(78,756),(30,94)]) null) (.tip 6 [(48,730),(78,756),(30,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(90,730),(36,731)]) null (.tip 6 [(30,94)]) null) (.tip 6 [(78,756),(30,94)]) null)) null) null (.tip 6 [(60,736),(30,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(48,736),(78,727),(30,94)]) (.tip 6 [(78,162),(30,94)]) null) null (.cut 741 ⟨735475,0,0,683869⟩ (.tip 6 [(78,162),(30,94)]) null null (.tip 6 [(78,162),(30,94)])) null) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(78,145),(48,744),(30,93)]) (.tip 6 [(78,145),(48,150),(30,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(90,145),(30,9)]) null null (.tip 6 [(30,94)])) null null) (.tip 6 [(48,84),(78,752),(30,94)]) null) null))

private theorem validNarrow216066707176 : ProductTree.inspect HighTotal.rows
    ⟨5,13,21,15⟩ 38901103 ⟨800899,820199,833899,844599⟩ tNarrow216066707176 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow216066707176 : blockedThree 2 n j gNarrow216066707176 :=
  rejectThree hij hj hbad hr 2 gNarrow216066707176 Narrow216066707176.sample wNarrow216066707176 44001827 38901103
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow216066707176)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow216066707176.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
