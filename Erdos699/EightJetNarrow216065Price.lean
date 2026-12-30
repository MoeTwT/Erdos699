module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow216065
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

private def wNarrow216065 (u : Bool) : Plan :=
  if u then ⟨[62, 46, 44, 44, 35, 19, 28, 22],[22, 11, 11, 4],[22, 14, 12, 5]⟩
  else ⟨[62, 46, 44, 44, 35, 19, 28, 22],[22, 14, 12, 5],[22, 11, 11, 4]⟩

private def tNarrow216065 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584334,811012⟩ null null (.cut 172 ⟨0,0,574177,830288⟩ null null (.tip 6 [(150,233),(162,229),(114,273)]) (.tip 6 [(150,758),(162,183),(114,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(264,236),(108,170),(114,114)]) (.tip 6 [(150,236),(162,183),(114,207)]) null)) (.cut 141 ⟨713600,0,0,807250⟩ (.tip 6 [(264,758),(114,93)]) null null (.tip 6 [(264,236),(114,93)])) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(150,736),(114,94)]) (.cut 94 ⟨746880,0,0,680033⟩ (.tip 6 [(150,730),(114,94)]) null null (.tip 6 [(114,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803403,671008⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(264,717),(108,670)]) (.tip 6 [(258,79),(114,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(258,86),(114,75)]) (.tip 6 [(258,79),(114,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(264,89),(108,75)]) (.tip 6 [(258,706),(114,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(258,670),(114,74)]) null (.tip 6 [(114,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(150,145),(222,91),(114,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(96,166),(276,719)]) (.tip 6 [(150,166),(114,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(150,4),(114,94)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(264,736),(108,17)]) null null (.tip 6 [(276,17),(114,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(96,4),(276,719),(114,94)]) (.tip 6 [(96,31),(276,0),(114,94)])) (.tip 6 [(276,719),(114,94)]) null) null)) null null (.cut 72 ⟨769976,0,726862,0⟩ (.tip 6 [(276,162),(18,94),(96,72)]) null (.tip 6 [(276,162),(114,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(150,730),(114,94)]) (.tip 6 [(96,25),(276,731),(114,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(96,736),(276,756),(114,94)]) (.tip 6 [(264,730),(108,756)])) (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(264,730),(108,756)]) (.tip 6 [(96,25),(276,756)]))) null (.tip 6 [(96,736),(276,96),(114,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(96,736),(276,756),(114,94)]) (.tip 6 [(150,736),(114,94)]) null) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(150,736),(222,19),(114,94)]) (.tip 6 [(96,672),(276,162),(114,94)]) null) null) null) null (.cut 94 ⟨746784,0,0,680129⟩ (.tip 6 [(276,162),(114,94)]) null null (.tip 6 [(276,162),(18,94),(96,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(210,145),(162,744),(114,93)]) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(96,145),(276,150)]) (.tip 6 [(264,145),(114,93)]) null null) null) (.cut 94 ⟨725024,0,0,701890⟩ (.tip 6 [(264,145),(114,9)]) null null (.tip 6 [(114,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(96,84),(276,752)]) (.tip 6 [(210,84),(162,705),(114,93)]) null null) null) null))

private theorem validNarrow216065 : ProductTree.inspect HighTotal.rows
    ⟨19,46,62,44⟩ 122910971 ⟨800899,820199,833899,844599⟩ tNarrow216065 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow216065 : blockedThree 2 n j gNarrow216065 :=
  rejectThree hij hj hbad hr 2 gNarrow216065 Narrow216065.sample wNarrow216065 76001827 122910971
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow216065)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow216065.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
