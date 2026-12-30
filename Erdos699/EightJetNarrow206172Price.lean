module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow206172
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

private def wNarrow206172 (u : Bool) : Plan :=
  if u then ⟨[44, 36, 30, 32, 25, 14, 19, 17],[17, 13, 8, 5],[15, 11, 6, 3]⟩
  else ⟨[44, 36, 30, 32, 25, 14, 19, 17],[15, 11, 6, 3],[17, 13, 8, 5]⟩

private def tNarrow206172 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,574490,829975⟩ null null (.tip 6 [(96,233),(132,229),(84,273)]) (.tip 6 [(48,758),(216,183)])) (.tip 6 [(180,118),(84,114)]) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(96,747),(132,148),(84,207)]) (.tip 6 [(132,229),(84,207)]) null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.tip 6 [(180,236),(84,170),(84,114)]) (.tip 6 [(180,164),(84,170),(84,114)])) (.tip 6 [(96,236),(132,183),(84,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(180,758),(84,93)]) (.tip 6 [(96,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(96,736),(84,94)]) (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(96,730),(84,94)]) null (.tip 6 [(96,736),(84,94)]) null)) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803637,670774⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(180,717),(84,670)]) (.tip 6 [(180,79),(84,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(180,86),(84,75)]) (.tip 6 [(180,79),(84,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(180,89),(84,75)]) (.tip 6 [(180,706),(84,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(180,670),(84,74)]) null (.tip 6 [(84,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(180,145),(84,91),(84,8)]) (.tip 6 [(96,145),(84,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(180,166),(84,719),(84,34)]) (.tip 6 [(96,166),(84,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,28),(132,719),(84,34)]) (.tip 6 [(96,28),(84,94)]) null null)) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(132,719),(84,34)]) (.tip 6 [(132,719),(84,34)])) (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(84,94)]) (.tip 6 [(84,94)])) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,166),(216,719)]) (.tip 6 [(96,166),(84,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(96,30),(84,94)]) (.tip 6 [(84,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 736 ⟨0,0,734909,705130⟩ null null (.tip 6 [(96,33),(84,94)]) (.tip 6 [(96,736),(84,94)])) (.tip 6 [(84,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(96,30),(84,94)]) (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(84,94)]) (.tip 6 [(216,0),(84,94)]))) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(132,719),(84,34)]) (.tip 6 [(132,31),(132,719),(84,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(84,94)]) (.tip 6 [(96,31),(84,94)])) null null) null) (.tip 6 [(216,719),(84,94)]) null) null))) null null (.cut 72 ⟨770251,0,726586,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(216,162),(84,94)]) null null (.tip 6 [(180,162),(84,72)])) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(216,162),(84,94)]) null null (.tip 6 [(216,162),(36,13),(48,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675848,754258,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730),(84,94)]) (.tip 6 [(48,25),(216,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(96,736),(168,756),(84,94)]) (.tip 6 [(48,736),(216,756),(84,94)]) null) (.tip 6 [(96,730),(168,756),(84,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(180,730)]) (.tip 6 [(48,25),(216,731)])) (.tip 6 [(216,756)]) null)) null (.tip 6 [(48,736),(216,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(48,736),(216,756),(84,94)]) (.tip 6 [(96,736),(84,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(96,736),(84,94)]) (.tip 6 [(96,736),(84,94)]) null) (.tip 6 [(96,672),(84,94)]) null) null null (.tip 6 [(216,727),(84,94)])) (.tip 6 [(216,162),(84,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨731805,0,0,687539⟩ (.tip 6 [(216,162),(84,94)]) null null (.tip 6 [(216,162),(84,94)])) null null (.tip 6 [(180,162),(84,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(132,145),(132,744),(84,732)]) (.tip 6 [(180,145),(84,93)]) null null) (.tip 6 [(132,744),(84,93)])) (.cut 77 ⟨0,733044,691141,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(48,145),(216,77)]) (.tip 6 [(180,145),(84,93)]) null null) (.tip 6 [(132,84),(132,150),(84,93)]) null) null) (.cut 94 ⟨726826,0,0,700086⟩ (.tip 6 [(96,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(48,84),(216,752)]) (.tip 6 [(132,84),(132,705),(84,93)]) null null) null) null))

private theorem validNarrow206172 : ProductTree.inspect HighTotal.rows
    ⟨14,36,44,30⟩ 88943847 ⟨800899,820199,833899,844599⟩ tNarrow206172 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow206172 : blockedThree 2 n j gNarrow206172 :=
  rejectThree hij hj hbad hr 2 gNarrow206172 Narrow206172.sample wNarrow206172 50001827 88943847
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow206172)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow206172.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
