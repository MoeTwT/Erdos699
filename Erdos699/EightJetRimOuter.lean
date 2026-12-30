module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim70717577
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

def g70717577 (u : Bool) : Holes := if u then (∅,{0,2,6,7}) else (∅,{0,1,5,7})

private def w70717577 (u : Bool) : Plan :=
  if u then ⟨[42,34,25,31,25,13,18,22],[13,10,3,2],[14,9,7,4]⟩
  else ⟨[42,34,25,31,25,13,18,22],[14,9,7,4],[13,10,3,2]⟩

private def t70717577 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(99,118),(153,183),(51,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(150,236),(102,170),(78,482)]) (.tip 6 [(72,236),(126,183),(78,207)]) null)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(150,758),(78,93)]) (.tip 6 [(72,758),(78,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨729426,0,0,697487⟩ (.tip 6 [(72,730),(78,94)]) null null (.tip 6 [(72,730),(78,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,792313,675926⟩ null null (.tip 6 [(150,726),(102,670)]) (.tip 6 [(174,79),(78,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(150,86),(24,79),(78,75)]) (.tip 6 [(174,79),(78,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696280,0,826474,0⟩ (.tip 6 [(150,89),(102,653)]) null (.tip 6 [(150,706),(24,78),(78,75)]) null) (.tip 6 [(150,706),(24,79),(78,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(150,730),(24,670),(78,74)]) null (.tip 6 [(78,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(72,145),(180,91),(78,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,166),(204,719)]) (.tip 6 [(72,166),(78,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(72,4),(78,94)]) (.tip 6 [(72,736),(180,17),(78,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(48,4),(204,719),(78,94)]) (.tip 6 [(48,31),(204,0),(78,94)])) (.tip 6 [(204,719),(78,94)]) null) null)) null null (.cut 72 ⟨770048,0,726789,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(204,162)]) (.tip 6 [(174,0),(78,72)]) null null) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(204,162),(78,94)]) null null (.tip 6 [(204,162),(30,13),(48,677)])) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(72,730),(78,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(150,730)]) null (.tip 6 [(78,94)]) null)) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 731 ⟨0,662186,771585,0⟩ null (.tip 6 [(204,731),(48,74)]) (.tip 6 [(48,25),(204,731)]) null) null (.tip 6 [(78,94)]) null)) (.cut 730 ⟨0,0,760462,697553⟩ null null (.cut 96 ⟨0,674572,756021,0⟩ null (.tip 6 [(72,730),(180,756),(78,94)]) (.tip 6 [(48,736),(204,756),(78,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(72,730),(180,756),(78,94)]) (.tip 6 [(204,756),(78,94)]) null)) null) null (.cut 94 ⟨749923,0,0,676989⟩ (.tip 6 [(72,736),(78,94)]) null null (.tip 6 [(78,72)])) null) (.cut 94 ⟨749923,0,0,676989⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(48,736),(204,727),(78,94)]) (.tip 6 [(48,672),(204,162),(78,94)]) null) null null (.cut 460 ⟨770000,0,730263,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(174,727),(78,72)]) (.tip 6 [(174,162),(78,72)]) null) null (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(174,162),(78,72)]) null (.tip 6 [(204,719),(30,94),(48,677)]) null) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(126,145),(126,744),(78,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(48,145),(204,150)]) (.tip 6 [(126,145),(126,77),(78,93)]) null null) null) (.cut 94 ⟨729426,0,0,697487⟩ (.tip 6 [(72,145),(78,94)]) null null (.tip 6 [(78,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(48,84),(204,752)]) (.tip 6 [(126,84),(126,705),(78,93)]) null null) null) null))

private theorem valid70717577 : ProductTree.inspect HighTotal.rows
    ⟨13,34,42,25⟩ 81897949 ⟨800899,820199,833899,844599⟩ t70717577 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed70717577 : blocked n j g70717577 :=
  reject hij hj hbad hr g70717577 Rim70717577.sample w70717577 66001827 81897949
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid70717577)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim70717577.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
