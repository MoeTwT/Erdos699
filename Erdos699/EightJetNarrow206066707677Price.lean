module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206066707677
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

private def wNarrow206066707677 (u : Bool) : Plan :=
  if u then ⟨[24, 19, 19, 23, 18, 6, 17, 16],[5, 3, 0, 0],[2, 6, 3, 0]⟩
  else ⟨[24, 19, 19, 23, 18, 6, 17, 16],[2, 6, 3, 0],[5, 3, 0, 0]⟩

private def tNarrow206066707677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 732 ⟨672224,712606,0,0⟩ (.cut 747 ⟨0,0,582797,812549⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,573982,830483⟩ null null (.cut 226 ⟨0,812546,566839,0⟩ null (.cut 129 ⟨610531,774990,0,838870⟩ (.cut 712 ⟨0,0,569543,840007⟩ null null (.tip 6 [(78,158),(66,224),(36,249)]) (.tip 6 [(78,133),(66,224),(36,249)])) (.tip 6 [(114,233)]) null (.cut 132 ⟨0,0,571275,835450⟩ null null (.tip 6 [(78,133),(66,224),(36,218)]) (.tip 6 [(114,132),(30,224)]))) (.cut 251 ⟨606019,809762,0,838649⟩ (.tip 6 [(66,135),(78,81),(36,194)]) (.tip 6 [(78,135),(36,127)]) null (.tip 6 [(78,81),(36,273)])) null) (.cut 224 ⟨0,811212,569041,0⟩ null (.cut 745 ⟨0,0,578999,820948⟩ null null (.tip 6 [(78,172),(66,148),(36,213)]) (.tip 6 [(114,746),(30,148)])) (.tip 6 [(114,229)]) null)) (.cut 172 ⟨0,0,573982,830483⟩ null null (.cut 712 ⟨0,0,569543,840007⟩ null null (.tip 6 [(78,158),(36,127)]) (.tip 6 [(114,133),(36,93)])) (.cut 745 ⟨0,0,578999,820948⟩ null null (.tip 6 [(114,172),(36,93)]) (.tip 6 [(114,746),(36,93)]))) null (.cut 196 ⟨633393,804025,0,808287⟩ (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(78,746),(66,148),(36,199)]) (.tip 6 [(114,229)]) null) (.cut 487 ⟨655441,798811,0,0⟩ (.tip 6 [(78,746),(36,199)]) (.tip 6 [(114,746),(36,93)]) null null) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(78,148),(36,93)]) (.tip 6 [(78,229),(36,207)]) null))) (.cut 725 ⟨0,801142,585606,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.tip 6 [(114,236),(30,170),(36,93)]) (.tip 6 [(114,164),(30,170),(36,93)])) (.cut 204 ⟨638084,809073,0,803740⟩ (.tip 6 [(66,747),(78,183),(36,207)]) (.cut 484 ⟨655093,800488,0,0⟩ (.tip 6 [(78,747),(66,175),(36,265)]) (.tip 6 [(114,747),(36,93)]) null null) null (.cut 148 ⟨0,810676,578067,0⟩ null (.tip 6 [(78,175),(36,93)]) (.tip 6 [(114,183)]) null)) null)) (.tip 6 [(78,758),(36,94)]) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(78,736),(36,94)]) (.tip 6 [(78,730),(36,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 86 ⟨0,0,802234,672177⟩ null null (.tip 6 [(114,717),(30,75)]) (.tip 6 [(114,86),(30,75)])) (.tip 6 [(114,89),(30,75)])) null (.tip 6 [(108,670),(36,72)]) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(114,145),(30,91)]) (.tip 6 [(78,145),(36,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(114,166),(30,719),(36,9)]) null null (.tip 6 [(114,719),(36,94)])) (.tip 6 [(30,29),(114,719),(36,94)])) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(30,166),(114,719)]) (.tip 6 [(78,166),(66,719),(36,94)]) null null) null) (.cut 0 ⟨0,698121,730500,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(30,30),(114,16),(36,94)]) (.tip 6 [(78,736),(66,16),(36,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(30,30),(114,15),(36,94)]) (.tip 6 [(114,719),(36,94)]) null) null))) null null (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(114,162),(36,94)]) null null (.tip 6 [(108,162),(36,72)]))) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(78,730),(66,731),(36,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(78,730),(36,94)]) (.tip 6 [(78,730),(66,731),(36,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(78,730),(66,756),(36,94)]) (.tip 6 [(30,736),(114,756),(36,94)]) null) null) null) null (.tip 6 [(78,736),(36,94)]) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(30,736),(114,727),(36,94)]) (.tip 6 [(30,672),(114,162),(36,94)]) null) null null (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(108,727),(36,72)]) (.tip 6 [(108,162),(36,72)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(66,145),(78,744),(36,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(114,145),(36,93)]) (.tip 6 [(78,91),(36,93)])) null null) (.cut 77 ⟨0,732820,691365,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(30,145),(114,77)]) (.tip 6 [(114,145),(36,93)]) null null) (.tip 6 [(66,84),(78,150),(36,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(114,145),(36,9)]) null null (.tip 6 [(36,94)])) null null) (.cut 802 ⟨659000,774378,0,0⟩ (.tip 6 [(30,84),(114,752)]) (.tip 6 [(66,84),(78,705),(36,93)]) null null) null) null))

private theorem validNarrow206066707677 : ProductTree.inspect HighTotal.rows
    ⟨6,19,24,19⟩ 48832715 ⟨800899,820199,833899,844599⟩ tNarrow206066707677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206066707677 : blockedThree 2 n j gNarrow206066707677 :=
  rejectThree hij hj hbad hr 2 gNarrow206066707677 Narrow206066707677.sample wNarrow206066707677 74001827 48832715
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206066707677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206066707677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
