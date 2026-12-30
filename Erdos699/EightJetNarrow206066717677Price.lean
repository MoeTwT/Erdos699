module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206066717677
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

private def wNarrow206066717677 (u : Bool) : Plan :=
  if u then ⟨[35, 26, 23, 27, 22, 9, 19, 18],[8, 5, 2, 0],[8, 6, 5, 1]⟩
  else ⟨[35, 26, 23, 27, 22, 9, 19, 18],[8, 6, 5, 1],[8, 5, 2, 0]⟩

private def tNarrow206066717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 491 ⟨664000,754465,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574708,829758⟩ null null (.tip 6 [(84,233),(102,183),(54,273)]) (.tip 6 [(84,758),(102,183),(54,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(138,236),(72,170),(54,482)]) (.tip 6 [(84,236),(102,183),(54,207)]) null)) (.cut 732 ⟨674216,710613,0,0⟩ (.tip 6 [(138,758),(54,93)]) (.tip 6 [(84,758),(54,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(84,736),(54,94)]) (.tip 6 [(84,730),(54,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(138,717),(72,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 86 ⟨0,0,808107,666304⟩ null null (.tip 6 [(138,86),(18,79),(54,75)]) (.tip 6 [(138,88),(18,79),(54,75)])) (.tip 6 [(156,79),(54,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 69 ⟨695280,0,827473,0⟩ (.tip 6 [(138,89),(72,653)]) null (.tip 6 [(138,706),(18,78),(54,75)]) null) (.tip 6 [(138,706),(18,79),(54,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(156,670),(54,74)]) null (.tip 6 [(54,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(84,145),(126,91),(54,94)]) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(54,166),(156,719)]) (.tip 6 [(84,166),(54,94)]) null null)) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(84,4),(54,94)]) (.tip 6 [(84,736),(126,17),(54,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(54,4),(156,719),(54,94)]) (.tip 6 [(54,31),(156,0),(54,94)])) (.tip 6 [(156,719),(54,94)]) null) null)) null null (.cut 72 ⟨768763,0,728074,0⟩ (.tip 6 [(156,162),(54,94)]) null (.tip 6 [(156,162),(54,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(84,730),(54,94)]) (.tip 6 [(54,25),(156,731),(54,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(84,730),(54,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(138,730),(72,731)]) null (.tip 6 [(54,94)]) null)) (.cut 730 ⟨0,0,760240,697775⟩ null null (.cut 96 ⟨0,674490,756104,0⟩ null (.tip 6 [(84,730),(126,756),(54,94)]) (.tip 6 [(54,736),(156,756),(54,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(84,730),(126,756),(54,94)]) (.tip 6 [(156,756),(54,94)]) null)) null) null) null (.tip 6 [(84,736),(54,94)]) null) (.cut 94 ⟨745208,0,0,681705⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(54,736),(156,727),(54,94)]) (.tip 6 [(54,672),(156,162),(54,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(156,727),(54,94)]) null (.tip 6 [(156,162),(54,94)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(108,145),(102,744),(54,93)]) (.cut 77 ⟨0,732390,691795,0⟩ null (.tip 6 [(108,145),(102,77),(54,93)]) (.tip 6 [(108,84),(102,150),(54,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(138,145),(54,9)]) null null (.tip 6 [(54,94)])) null null) (.tip 6 [(54,84),(156,752),(54,94)]) null) null))

private theorem validNarrow206066717677 : ProductTree.inspect HighTotal.rows
    ⟨9,26,35,23⟩ 66856313 ⟨800899,820199,833899,844599⟩ tNarrow206066717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206066717677 : blockedThree 2 n j gNarrow206066717677 :=
  rejectThree hij hj hbad hr 2 gNarrow206066717677 Narrow206066717677.sample wNarrow206066717677 77001827 66856313
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206066717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206066717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
