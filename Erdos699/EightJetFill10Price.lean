module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetFill10
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The site (1,0) and its reflection are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null1 : ProductTree.Branch := .tip 1 []

private def tree1 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null1 null1 (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null1 null1 (.cut 215 ⟨627707,796410,0,816685⟩ (.cut 172 ⟨0,0,575271,829194⟩ null1 null1 (.cut 224 ⟨0,811319,568934,0⟩ null1 (.tip 6 [(96,233),(234,224),(108,127)]) (.tip 6 [(96,135),(234,229),(108,273)]) null1) (.cut 224 ⟨0,811212,569041,0⟩ null1 (.tip 6 [(102,758),(240,148),(102,208)]) (.tip 6 [(342,229)]) null1)) (.cut 172 ⟨0,0,575271,829194⟩ null1 null1 (.tip 6 [(96,233),(108,127)]) (.tip 6 [(204,758),(108,114)])) null1 (.cut 224 ⟨0,811212,569041,0⟩ null1 (.cut 483 ⟨654188,805988,0,0⟩ (.cut 175 ⟨0,808141,581390,0⟩ null1 (.tip 6 [(96,747),(234,175),(108,265)]) (.tip 6 [(234,148),(108,207)]) null1) (.cut 484 ⟨655093,800488,0,0⟩ (.tip 6 [(96,747),(108,265)]) (.tip 6 [(204,747),(108,114)]) null1 null1) null1 null1) (.tip 6 [(234,229),(108,207)]) null1)) (.cut 725 ⟨0,801142,585606,0⟩ null1 (.cut 164 ⟨0,0,595654,789901⟩ null1 null1 (.tip 6 [(204,236),(138,170),(108,114)]) (.cut 90 ⟨0,0,599609,775548⟩ null1 null1 (.tip 6 [(204,164),(138,170),(108,114)]) (.tip 6 [(204,90),(138,170),(108,114)]))) (.cut 224 ⟨0,811212,569041,0⟩ null1 (.cut 483 ⟨654188,805988,0,0⟩ (.tip 6 [(96,747),(234,148),(108,265)]) (.tip 6 [(96,747),(234,725),(108,265)]) null1 null1) (.tip 6 [(234,229),(108,207)]) null1) null1)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(204,758),(108,732)]) (.tip 6 [(96,758),(108,94)]) null1 null1) null1 null1) (.cut 92 ⟨0,706556,713853,0⟩ null1 (.cut 670 ⟨0,647666,778285,0⟩ null1 (.cut 26 ⟨0,0,771000,685173⟩ null1 null1 (.cut 94 ⟨729864,0,0,697048⟩ (.tip 6 [(204,730)]) null1 null1 (.tip 6 [(96,730),(108,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null1 null1 (.cut 86 ⟨0,0,804407,670004⟩ null1 null1 (.tip 6 [(204,717),(30,79),(108,75)]) (.tip 6 [(204,86),(30,79),(108,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null1 (.tip 6 [(204,89),(30,653),(108,75)]) (.tip 6 [(204,706),(30,79),(108,75)]) null1)) null1 (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(234,670),(108,74)]) null1 (.tip 6 [(108,72)]) null1) null1)) (.cut 21 ⟨0,680058,748500,0⟩ null1 (.cut 672 ⟨0,0,736338,703497⟩ null1 null1 (.cut 94 ⟨729864,0,0,697048⟩ (.tip 6 [(96,736),(108,94)]) null1 null1 (.tip 6 [(108,94)])) (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null1 (.cut 24 ⟨0,0,768500,686663⟩ null1 null1 (.tip 6 [(96,730),(108,94)]) (.tip 6 [(342,731),(108,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null1 (.tip 6 [(96,730),(246,756),(108,94)]) (.tip 6 [(342,756),(108,94)]) null1) null1) null1 (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(96,736),(108,94)]) null1 null1 (.tip 6 [(108,72)])) null1)) (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null1 null1 (.cut 27 ⟨0,0,715000,724491⟩ null1 null1 (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(204,145),(138,91)]) (.tip 6 [(96,145),(108,94)]) null1 null1) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 110 ⟨0,702002,720946,0⟩ null1 (.tip 6 [(342,719)]) (.tip 6 [(342,719)]) null1) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(204,166),(138,719),(108,34)]) (.tip 6 [(96,166),(108,94)]) null1 null1) null1 null1)) (.cut 719 ⟨0,701050,722469,0⟩ null1 (.cut 32 ⟨0,0,730500,714919⟩ null1 null1 (.cut 4 ⟨0,0,728000,716957⟩ null1 null1 (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(108,29),(234,719),(108,34)]) (.tip 6 [(96,29),(108,94)]) null1 null1) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 31 ⟨0,0,729500,715668⟩ null1 null1 (.tip 6 [(108,30),(234,719),(108,34)]) (.tip 6 [(234,15),(108,34)])) (.cut 31 ⟨0,0,729500,715668⟩ null1 null1 (.tip 6 [(96,30),(108,94)]) (.tip 6 [(342,15),(108,94)])) null1 null1)) (.cut 672 ⟨0,0,736338,703497⟩ null1 null1 (.cut 16 ⟨0,697367,731000,0⟩ null1 (.cut 17 ⟨0,695395,732500,0⟩ null1 (.tip 6 [(96,736),(108,94)]) (.tip 6 [(108,94)]) null1) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(234,0),(108,34)]) (.tip 6 [(342,0),(108,94)]) null1 null1) null1) (.tip 6 [(342,727),(108,94)]))) (.tip 6 [(342,719),(108,94)]) null1)) null1 null1 (.cut 686 ⟨773745,0,721698,0⟩ (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null1 (.tip 6 [(342,727),(108,94)]) (.tip 6 [(342,162),(108,94)]) null1) null1 (.tip 6 [(342,162),(108,94)]) null1) null1 (.tip 6 [(342,719),(108,94)]) null1)) null1) null1) (.cut 720 ⟨0,748768,627337,0⟩ null1 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null1 (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(108,145),(234,744),(108,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null1 null1 (.tip 6 [(204,145),(108,93)]) (.tip 6 [(234,91),(108,93)])) null1 null1) (.cut 658 ⟨0,733839,686149,0⟩ null1 (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(342,77)]) (.tip 6 [(204,145),(108,93)]) null1 null1) (.tip 6 [(108,84),(234,658),(108,93)]) null1) null1) (.cut 94 ⟨729864,0,0,697048⟩ (.tip 6 [(96,145),(108,94)]) null1 null1 (.tip 6 [(108,94)])) null1 null1) (.cut 802 ⟨659000,774378,0,0⟩ (.tip 6 [(342,752)]) (.tip 6 [(108,84),(234,705),(108,93)]) null1 null1) null1) null1))

private def plan1 (u : Bool) : Plan :=
  if u then ⟨[57, 57, 34, 39, 31, 18, 22, 19],[22, 12, 9, 4],[18, 16, 9, 4]⟩
  else ⟨[57, 57, 34, 39, 31, 18, 22, 19],[18, 16, 9, 4],[22, 12, 9, 4]⟩

private theorem valid1 : ProductTree.inspect HighTotal.rows
    ⟨18,57,57,34⟩ 118941215 ⟨800899,820199,833899,844599⟩ tree1 = true := by
  decide +kernel

theorem pair10 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    0 ∈ strongMarks n j 1 ∧ 1 ∈ strongMarks n j 1 := by
  have h := force_pair hij hj hbad hr (fun u => (1,if u then 1 else 0))
    (fun u => (1,if u then 1 else 0)) Fill10.sample plan1 64001827 118941215
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid1)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Fill10.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))
  exact ⟨(h false).elim id id, (h true).elim id id⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.FilledRows
