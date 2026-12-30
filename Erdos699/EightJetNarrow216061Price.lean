module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow216061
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

private def wNarrow216061 (u : Bool) : Plan :=
  if u then ⟨[52, 41, 39, 39, 31, 17, 26, 19],[21, 13, 11, 5],[18, 9, 9, 3]⟩
  else ⟨[52, 41, 39, 39, 31, 17, 26, 19],[18, 9, 9, 3],[21, 13, 11, 5]⟩

private def tNarrow216061 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 747 ⟨0,0,583560,811786⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,573982,830483⟩ null null (.tip 6 [(132,233),(144,229),(102,273)]) (.tip 6 [(66,172),(246,183)])) (.cut 172 ⟨0,0,573982,830483⟩ null null (.tip 6 [(234,233),(102,93)]) (.tip 6 [(234,172),(102,93)])) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(168,746),(144,148),(36,93),(66,207)]) (.tip 6 [(144,229),(102,207)]) null)) (.cut 66 ⟨0,799122,587959,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.tip 6 [(234,236),(78,170),(102,93)]) (.tip 6 [(234,164),(78,170),(102,93)])) (.cut 148 ⟨0,810009,578734,0⟩ null (.tip 6 [(168,747),(144,175),(36,93),(66,265)]) (.tip 6 [(144,183),(102,207)]) null) null)) (.tip 6 [(132,758),(102,94)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(132,736),(102,94)]) (.cut 94 ⟨747033,0,0,679880⟩ (.tip 6 [(132,730),(102,94)]) null null (.tip 6 [(102,72)]))) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 86 ⟨0,0,802544,671867⟩ null null (.tip 6 [(234,717),(78,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(210,86),(102,75)]) (.tip 6 [(210,79),(102,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(234,89),(78,75)]) (.tip 6 [(234,706),(78,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(210,670),(102,74)]) null (.tip 6 [(102,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(234,145)]) (.tip 6 [(246,91)])) (.tip 6 [(132,145),(102,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(234,166),(78,719),(102,34)]) (.tip 6 [(132,166),(102,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(168,28),(144,719),(102,34)]) (.tip 6 [(132,28),(102,94)]) null null)) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(144,719),(102,34)]) (.tip 6 [(144,719),(102,34)])) (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(102,94)]) (.tip 6 [(102,94)])) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(66,166),(246,719)]) (.tip 6 [(132,166),(102,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(132,30),(102,94)]) (.tip 6 [(102,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(234,736)]) null null (.tip 6 [(102,94)])) (.tip 6 [(102,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(132,30),(102,94)]) (.tip 6 [(66,32),(246,0),(102,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(144,719),(102,34)]) (.tip 6 [(168,31),(144,719),(102,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(102,94)]) (.tip 6 [(132,31),(102,94)])) null null) null) (.tip 6 [(246,719),(102,94)]) null) null))) null null (.cut 72 ⟨770453,0,726385,0⟩ (.tip 6 [(246,162),(36,94),(66,72)]) null (.tip 6 [(246,162),(102,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675338,754769,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730),(102,94)]) (.tip 6 [(66,25),(246,731),(102,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(66,736),(246,756),(102,94)]) (.tip 6 [(132,730),(180,756),(102,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(234,730),(78,731)]) (.tip 6 [(246,756)]) null)) null (.tip 6 [(66,736),(246,96),(102,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(66,736),(246,756),(102,94)]) (.tip 6 [(132,736),(102,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(132,736),(180,19),(102,94)]) (.tip 6 [(132,672),(102,94)]) null) null null (.tip 6 [(246,727),(102,94)])) (.tip 6 [(246,162),(102,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(246,162),(102,94)]) null null (.tip 6 [(246,162),(102,94)])) null null (.tip 6 [(210,162),(102,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(168,145),(144,744),(102,732)]) (.tip 6 [(234,145),(102,93)]) null null) (.tip 6 [(144,744),(102,93)])) (.cut 77 ⟨0,732793,691393,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(66,145),(246,77)]) (.tip 6 [(234,145),(102,93)]) null null) (.tip 6 [(168,84),(144,150),(102,93)]) null) null) (.cut 94 ⟨725239,0,0,701674⟩ (.tip 6 [(234,145),(102,9)]) null null (.tip 6 [(102,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(66,84),(246,752)]) (.tip 6 [(168,84),(144,705),(102,93)]) null null) null) null))

private theorem validNarrow216061 : ProductTree.inspect HighTotal.rows
    ⟨17,41,52,39⟩ 106911355 ⟨800899,820199,833899,844599⟩ tNarrow216061 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow216061 : blockedThree 2 n j gNarrow216061 :=
  rejectThree hij hj hbad hr 2 gNarrow216061 Narrow216061.sample wNarrow216061 68001827 106911355
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow216061)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow216061.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
