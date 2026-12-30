module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow20656676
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

private def wNarrow20656676 (u : Bool) : Plan :=
  if u then ⟨[44, 34, 29, 32, 26, 14, 21, 17],[14, 7, 5, 2],[16, 13, 9, 5]⟩
  else ⟨[44, 34, 29, 32, 26, 14, 21, 17],[16, 13, 9, 5],[14, 7, 5, 2]⟩

private def tNarrow20656676 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574690,829775⟩ null null (.tip 6 [(90,233),(120,183),(84,273)]) (.tip 6 [(90,758),(120,183),(84,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(174,236),(90,170),(84,302)]) (.tip 6 [(90,236),(120,183),(84,207)]) null)) (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(174,758),(84,93)]) (.tip 6 [(90,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(90,736),(84,94)]) (.tip 6 [(90,730),(84,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791693,676546⟩ null null (.tip 6 [(174,726),(90,670)]) (.tip 6 [(180,79),(84,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(174,86),(6,79),(84,75)]) (.tip 6 [(180,79),(84,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(174,89),(6,653),(84,75)]) (.tip 6 [(174,706),(6,79),(84,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(174,730),(6,670),(84,74)]) null (.tip 6 [(84,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(174,145),(90,91),(84,8)]) (.tip 6 [(90,145),(84,94)]) null null) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(204,719)]) (.tip 6 [(90,166),(84,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(90,4),(84,94)]) (.tip 6 [(90,32),(84,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(174,736),(90,17)]) null null (.tip 6 [(204,17),(84,94)]))) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(204,719),(84,94)]) (.tip 6 [(60,4),(204,719),(84,94)])) (.tip 6 [(60,31),(204,0),(84,94)])) (.tip 6 [(204,719),(84,94)]) null) null)) null null (.cut 72 ⟨770251,0,726586,0⟩ (.tip 6 [(204,162),(24,94),(60,72)]) null (.tip 6 [(204,162),(84,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675061,755045,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(90,730),(84,94)]) (.tip 6 [(60,25),(204,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(204,756),(84,94)]) (.tip 6 [(90,730),(174,756),(84,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(174,730)]) (.tip 6 [(60,25),(204,731)])) (.tip 6 [(204,756)]) null)) null (.tip 6 [(60,736),(204,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(204,756),(84,94)]) (.tip 6 [(90,736),(84,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(60,736),(204,727),(84,94)]) null null (.tip 6 [(204,727),(84,94)])) (.tip 6 [(204,162),(84,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(204,162),(84,94)]) null null (.tip 6 [(180,162),(84,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(144,145),(120,744),(84,732)]) (.tip 6 [(174,145),(90,91),(84,93)]) null null) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(60,145),(204,150)]) (.tip 6 [(174,145),(84,93)]) null null) null) (.cut 94 ⟨727630,0,0,699283⟩ (.tip 6 [(90,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(204,752)]) (.tip 6 [(144,84),(120,705),(84,93)]) null null) null) null))

private theorem validNarrow20656676 : ProductTree.inspect HighTotal.rows
    ⟨14,34,44,29⟩ 86917861 ⟨800899,820199,833899,844599⟩ tNarrow20656676 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow20656676 : blockedThree 2 n j gNarrow20656676 :=
  rejectThree hij hj hbad hr 2 gNarrow20656676 Narrow20656676.sample wNarrow20656676 59001827 86917861
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow20656676)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow20656676.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
