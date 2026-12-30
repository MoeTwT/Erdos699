module

public import Erdos699.EightJetSplit27
public import Erdos699.EightJetLater5272
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # A four-row exclusion from a line interpolation table -/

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

private def wLater5272 (u : Bool) : Plan :=
  if u then ⟨[69,56,42,48,39,25,28,27],[25,19,13,4],[24,18,5,5]⟩
  else ⟨[69,56,42,48,39,25,28,27],[24,18,5,5],[25,19,13,4]⟩

private def tLater5272 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip 6 [(165,118),(249,183),(87,273)]) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(252,236),(162,170),(150,302)]) (.tip 6 [(102,236),(186,183),(150,207)]) null)) (.tip 6 [(252,758),(150,93)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(102,730),(150,94)]) null null (.tip 6 [(150,94)])) (.cut 74 ⟨724872,0,774907,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,792178,676061⟩ null null (.tip 6 [(252,726),(12,670),(150,61)]) (.tip 6 [(264,79),(150,75)])) (.cut 76 ⟨706705,0,806873,0⟩ (.tip 6 [(252,86),(162,79)]) null (.tip 6 [(252,86),(12,79),(150,75)]) null)) (.cut 70 ⟨698608,0,821438,0⟩ (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(252,89),(162,653)]) (.tip 6 [(252,706),(162,79)]) null) null (.cut 73 ⟨703789,0,809877,0⟩ (.tip 6 [(252,706),(162,79)]) null (.tip 6 [(264,79),(150,75)]) null) null)) null (.cut 794 ⟨746000,0,755586,0⟩ (.tip 6 [(102,730),(150,94)]) null (.tip 6 [(150,94)]) null) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(252,145),(162,91),(150,8)]) null null (.tip 6 [(336,91),(150,94)])) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(252,166),(162,719),(150,9)]) null null (.tip 6 [(336,719),(150,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(78,29),(336,719),(150,94)]) null null (.tip 6 [(336,719),(150,94)]))) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(78,166),(336,719),(150,94)]) null null (.tip 6 [(336,719),(150,94)])) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 94 ⟨726363,0,0,700550⟩ (.tip 6 [(102,30),(150,94)]) null null (.tip 6 [(150,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(102,736),(150,94)]) (.tip 6 [(150,94)]) null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(78,30),(336,162)]) (.cut 94 ⟨726363,0,0,700550⟩ (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(228,30),(186,0),(150,35)]) (.tip 6 [(78,30),(336,0),(150,94)]) null null) null null (.tip 6 [(336,0),(150,94)])) null null) null))) (.cut 760 ⟨0,675736,754370,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(102,730),(150,94)]) (.tip 6 [(78,25),(336,731),(150,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(78,736),(336,756),(150,94)]) (.tip 6 [(102,730),(312,756),(150,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(252,730)]) (.tip 6 [(78,26),(336,731)])) (.tip 6 [(336,756)]) null)) null (.tip 6 [(78,736),(336,96),(150,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(78,736),(336,756),(150,94)]) (.tip 6 [(102,736),(150,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(78,736),(336,727),(150,94)]) null null (.tip 6 [(336,727),(150,94)])) (.tip 6 [(336,162),(150,94)]) null) null) null)) null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(102,145),(312,91),(150,94)]) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 29 ⟨0,0,727500,717437⟩ null null (.cut 28 ⟨0,0,724500,721004⟩ null null (.tip 6 [(102,166),(312,719),(150,94)]) (.tip 6 [(78,3),(336,719),(150,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(228,4),(186,0),(150,34)]) (.tip 6 [(78,4),(336,0),(150,94)]) null null)) (.tip 6 [(78,166),(336,719),(150,94)]) null)) null null (.cut 686 ⟨774242,0,721201,0⟩ (.tip 6 [(336,162),(150,94)]) null (.tip 6 [(336,719),(150,94)]) null)) null) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(228,145),(186,744),(150,93)]) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(78,145),(336,150)]) (.tip 6 [(252,145),(150,93)]) null null) null) (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(102,145),(150,94)]) null null (.tip 6 [(150,94)])) null null) (.cut 491 ⟨664000,754465,0,0⟩ (.tip 6 [(78,84),(336,752)]) (.tip 6 [(228,84),(186,705),(150,93)]) null null) null) null))

private theorem validLater5272 : ProductTree.inspect HighTotal.rows
    ⟨25,56,69,42⟩ 137918607 ⟨800899,820199,833899,844599⟩ tLater5272 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedLater5272 : blockedFour n j gLater5272 :=
  rejectFour hij hj hbad hr gLater5272 Later5272.sample wLater5272 83001827 137918607
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validLater5272)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Later5272.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
