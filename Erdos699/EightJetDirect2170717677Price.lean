module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetDirect2170717677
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

def gDirect2170717677 (u : Bool) : TripleHoles := if u then ({1},∅,{0,1,6,7}) else ({1},∅,{0,1,6,7})

private def wDirect2170717677 (u : Bool) : Plan :=
  if u then ⟨[25, 15, 17, 18, 14, 5, 10, 15],[6, 0, 3, 0],[6, 0, 3, 0]⟩
  else ⟨[25, 15, 17, 18, 14, 5, 10, 15],[6, 0, 3, 0],[6, 0, 3, 0]⟩

private def tDirect2170717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 802 ⟨659000,774378,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(81,118),(69,183),(21,273)]) (.tip 6 [(81,236),(69,183),(21,207)])) (.tip 6 [(102,758),(30,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 94 ⟨724902,0,0,702011⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.tip 6 [(60,145),(90,719),(30,94)]) (.tip 6 [(60,736),(90,162),(30,94)])) null null (.tip 6 [(90,162),(30,94)])) (.cut 749 ⟨747613,0,743222,0⟩ (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,730),(90,756),(30,94)]) (.tip 6 [(60,736),(90,727),(30,94)]) null) null (.cut 741 ⟨735177,0,0,684167⟩ (.tip 6 [(60,736),(90,727),(30,94)]) null null (.tip 6 [(90,727),(30,72)])) null)) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791500,676739⟩ null null (.tip 6 [(102,726),(48,670)]) (.tip 6 [(30,717),(90,79),(30,75)])) (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(102,86),(18,79),(30,75)]) (.tip 6 [(30,88),(90,79),(30,75)]))) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(102,89),(18,653),(30,75)]) (.tip 6 [(102,706),(18,79),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(102,730),(18,670),(30,74)]) null (.tip 6 [(30,94)]) null) null) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(60,730),(90,731)]) null (.tip 6 [(90,96),(30,94)]) null) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(90,756),(30,94)]) (.tip 6 [(90,727),(30,94)]) null) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(60,145),(90,150)]) (.tip 6 [(72,145),(78,91),(30,94)]) null null) (.tip 6 [(60,84),(90,752),(30,94)]) null) null))

private theorem validDirect2170717677 : ProductTree.inspect HighTotal.rows
    ⟨5,15,25,17⟩ 44866947 ⟨800899,820199,833899,844599⟩ tDirect2170717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedDirect2170717677 : blockedThree 2 n j gDirect2170717677 :=
  rejectThree hij hj hbad hr 2 gDirect2170717677 Direct2170717677.sample wDirect2170717677 56001827 44866947
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validDirect2170717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Direct2170717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
