module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow61657071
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

private def wNarrow61657071 (u : Bool) : Plan :=
  if u then ⟨[40, 29, 23, 28, 22, 12, 19, 15],[14, 9, 7, 4],[13, 6, 6, 2]⟩
  else ⟨[40, 29, 23, 28, 22, 12, 19, 15],[13, 6, 6, 2],[14, 9, 7, 4]⟩

private def tNarrow61657071 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,588378,810176⟩ null null (.tip 6 [(102,758),(138,183),(36,273)]) (.tip 6 [(102,236),(138,183),(36,207)])) (.tip 6 [(138,758),(72,93)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨729507,0,0,697407⟩ (.tip 6 [(66,730),(72,94)]) null null (.tip 6 [(66,730),(72,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,802113,672299⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(138,726),(102,670)]) (.tip 6 [(168,79),(72,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808857,664301⟩ null null (.tip 6 [(138,86),(30,79),(72,75)]) (.tip 6 [(138,88),(30,79),(72,75)])) (.tip 6 [(168,79),(72,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨696104,0,826649,0⟩ (.tip 6 [(138,89),(102,653)]) null (.tip 6 [(138,706),(30,78),(72,75)]) null) (.tip 6 [(138,706),(30,79),(72,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(138,730),(30,670),(72,74)]) null (.tip 6 [(72,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(66,145),(174,91),(72,94)]) (.tip 6 [(66,166),(174,719),(72,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.tip 6 [(66,736),(174,17),(72,94)]) (.tip 6 [(66,4),(174,162),(72,94)]) null)) null null (.cut 72 ⟨769822,0,727015,0⟩ (.tip 6 [(174,162),(72,94)]) null (.tip 6 [(174,162),(72,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(66,730),(72,94)]) (.tip 6 [(66,25),(174,731),(72,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(66,730),(174,756),(72,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(138,730),(102,731)]) (.tip 6 [(174,756)]) null)) null (.tip 6 [(66,736),(174,96),(72,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(66,736),(174,756),(72,94)]) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(66,736),(174,19),(72,94)]) (.tip 6 [(66,672),(174,162),(72,94)]) null) null) null) null (.cut 94 ⟨749981,0,0,676931⟩ (.tip 6 [(174,162),(72,94)]) null null (.tip 6 [(168,162),(72,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(138,145),(102,744),(72,93)]) (.tip 6 [(138,84),(102,150),(72,93)]) null) (.cut 94 ⟨729507,0,0,697407⟩ (.tip 6 [(66,145),(72,94)]) null null (.tip 6 [(72,94)])) null null) (.tip 6 [(66,84),(174,752),(72,94)]) null) null))

private theorem validNarrow61657071 : ProductTree.inspect HighTotal.rows
    ⟨12,29,40,23⟩ 74928171 ⟨800899,820199,833899,844599⟩ tNarrow61657071 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow61657071 : blockedThree 2 n j gNarrow61657071 :=
  rejectThree hij hj hbad hr 2 gNarrow61657071 Narrow61657071.sample wNarrow61657071 52001827 74928171
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow61657071)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow61657071.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
