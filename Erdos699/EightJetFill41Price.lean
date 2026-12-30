module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetFill41
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The site (4,1) and its reflection are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null11 : ProductTree.Branch := .tip 1 []

private def tree11 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null11 null11 (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null11 null11 (.cut 172 ⟨0,0,574968,829497⟩ null11 null11 (.tip 6 [(66,233),(102,183),(66,273)]) (.tip 6 [(66,758),(102,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null11 (.tip 6 [(132,236),(78,170),(66,302)]) (.tip 6 [(66,236),(102,183),(66,207)]) null11)) (.tip 6 [(132,758),(66,93)]) null11 null11) (.cut 92 ⟨0,706557,713853,0⟩ null11 (.cut 670 ⟨0,646568,779383,0⟩ null11 (.cut 23 ⟨0,0,762000,692025⟩ null11 null11 (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,730),(66,94)]) null11 null11 (.tip 6 [(66,730),(66,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null11 null11 (.cut 86 ⟨0,0,801895,672516⟩ null11 null11 (.cut 717 ⟨0,0,791983,676256⟩ null11 null11 (.tip 6 [(132,726),(78,670)]) (.tip 6 [(144,79),(66,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null11 (.tip 6 [(132,86),(12,79),(66,75)]) (.tip 6 [(144,79),(66,75)]) null11)) (.cut 78 ⟨0,635933,818948,0⟩ null11 (.tip 6 [(132,89),(12,653),(66,75)]) (.tip 6 [(132,706),(12,79),(66,75)]) null11)) null11 (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(132,730),(12,670),(66,74)]) null11 (.tip 6 [(66,94)]) null11) null11)) (.cut 672 ⟨0,0,736338,703497⟩ null11 null11 (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null11 null11 (.cut 27 ⟨0,0,715000,724491⟩ null11 null11 (.tip 6 [(66,145),(144,91),(66,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(42,166),(168,719)]) (.tip 6 [(66,166),(66,94)]) null11 null11)) (.cut 16 ⟨0,697367,731000,0⟩ null11 (.cut 5 ⟨0,0,732500,713648⟩ null11 null11 (.cut 31 ⟨0,0,729500,715668⟩ null11 null11 (.tip 6 [(66,4),(66,94)]) (.tip 6 [(66,32),(66,94)])) (.tip 6 [(66,736),(144,17),(66,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null11 (.cut 30 ⟨0,0,729000,716075⟩ null11 null11 (.tip 6 [(42,4),(168,719),(66,94)]) (.tip 6 [(42,31),(168,0),(66,94)])) (.tip 6 [(168,719),(66,94)]) null11) null11)) null11 null11 (.cut 72 ⟨770160,0,726677,0⟩ (.tip 6 [(168,162),(24,94),(42,72)]) null11 (.tip 6 [(168,162),(66,94)]) null11)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675538,754568,0⟩ null11 (.cut 731 ⟨0,662514,771257,0⟩ null11 (.cut 24 ⟨0,0,768500,686663⟩ null11 null11 (.tip 6 [(66,730),(66,94)]) (.tip 6 [(42,25),(168,731),(66,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null11 null11 (.cut 730 ⟨0,0,759722,698293⟩ null11 null11 (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,730),(144,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null11 (.cut 24 ⟨0,0,768500,686663⟩ null11 null11 (.tip 6 [(132,730)]) (.tip 6 [(42,25),(168,731)])) (.tip 6 [(168,756)]) null11)) null11 (.tip 6 [(42,736),(168,96),(66,94)]) null11) null11) (.cut 20 ⟨0,684288,745500,0⟩ null11 (.cut 21 ⟨0,680058,748500,0⟩ null11 (.tip 6 [(42,736),(168,756),(66,94)]) (.tip 6 [(66,736),(66,94)]) null11) (.cut 17 ⟨0,695395,732500,0⟩ null11 (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(42,736),(168,727),(66,94)]) null11 null11 (.tip 6 [(168,727),(66,94)])) (.tip 6 [(168,162),(66,94)]) null11) null11) null11) null11 (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(168,162),(66,94)]) null11 null11 (.tip 6 [(144,162),(66,72)])) null11)) null11) (.cut 705 ⟨0,748165,628844,0⟩ null11 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null11 (.tip 6 [(108,145),(102,744),(66,93)]) (.cut 303 ⟨672000,731184,0,0⟩ (.tip 6 [(42,145),(168,150)]) (.tip 6 [(108,145),(102,77),(66,93)]) null11 null11) null11) (.cut 94 ⟨728472,0,0,698441⟩ (.tip 6 [(66,145),(66,94)]) null11 null11 (.tip 6 [(66,94)])) null11 null11) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(42,84),(168,752)]) (.tip 6 [(108,84),(102,705),(66,93)]) null11 null11) null11) null11))

private def plan11 (u : Bool) : Plan :=
  if u then ⟨[35, 28, 22, 25, 23, 11, 14, 12],[13, 9, 6, 0],[13, 7, 6, 3]⟩
  else ⟨[35, 28, 22, 25, 23, 11, 14, 12],[13, 7, 6, 3],[13, 9, 6, 0]⟩

private theorem valid11 : ProductTree.inspect HighTotal.rows
    ⟨11,28,35,22⟩ 68964359 ⟨800899,820199,833899,844599⟩ tree11 = true := by
  decide +kernel

theorem pair41 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    1 ∈ strongMarks n j 4 ∧ 3 ∈ strongMarks n j 4 := by
  have h := force_pair hij hj hbad hr (fun u => (4,if u then 3 else 1))
    (fun u => (4,if u then 3 else 1)) Fill41.sample plan11 44001827 68964359
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid11)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Fill41.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))
  exact ⟨(h false).elim id id, (h true).elim id id⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
