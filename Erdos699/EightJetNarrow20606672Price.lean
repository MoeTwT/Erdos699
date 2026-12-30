module

public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetNarrow20606672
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

private def wNarrow20606672 (u : Bool) : Plan :=
  if u then ⟨[55, 45, 38, 40, 32, 18, 25, 22],[20, 16, 8, 5],[17, 15, 7, 4]⟩
  else ⟨[55, 45, 38, 40, 32, 18, 25, 22],[17, 15, 7, 4],[20, 16, 8, 5]⟩

private def tNarrow20606672 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 217 ⟨624866,794550,0,820949⟩ (.cut 172 ⟨0,0,574411,830054⟩ null null (.tip 6 [(120,233),(162,229),(108,273)]) (.tip 6 [(60,758),(270,183)])) (.tip 6 [(228,118),(108,114)]) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(120,747),(162,148),(108,207)]) (.tip 6 [(162,229),(108,207)]) null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.cut 164 ⟨0,0,595315,790240⟩ null null (.tip 6 [(228,236),(102,170),(108,114)]) (.tip 6 [(228,164),(102,170),(108,114)])) (.tip 6 [(120,236),(162,183),(108,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(228,758),(108,93)]) (.tip 6 [(120,758),(108,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(120,736),(108,94)]) (.tip 6 [(120,730),(108,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.tip 6 [(228,726),(102,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(228,86),(102,75)]) (.tip 6 [(222,79),(108,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(228,89),(102,75)]) (.tip 6 [(222,706),(108,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(228,730),(102,74)]) null (.tip 6 [(108,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(228,145),(102,91),(108,8)]) (.tip 6 [(120,145),(108,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(228,166),(102,719),(108,34)]) (.tip 6 [(120,166),(108,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(168,28),(162,719),(108,34)]) (.tip 6 [(120,28),(108,94)]) null null)) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(168,29),(162,719),(108,34)]) (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(108,94)]) (.tip 6 [(108,94)])) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(60,166),(270,719)]) (.tip 6 [(120,166),(108,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(120,30),(108,94)]) (.tip 6 [(108,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(228,736)]) null null (.tip 6 [(108,94)])) (.tip 6 [(108,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(120,30),(108,94)]) (.tip 6 [(60,32),(270,0),(108,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(162,719),(108,34)]) (.tip 6 [(168,31),(162,719),(108,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(108,94)]) (.tip 6 [(120,31),(108,94)])) null null) null) (.tip 6 [(270,719),(108,94)]) null) null))) null null (.cut 72 ⟨770461,0,726376,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(270,162),(108,94)]) null null (.tip 6 [(222,162),(108,72)])) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(270,162),(108,94)]) null null (.tip 6 [(270,162),(48,13),(60,677)])) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675848,754258,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(120,730),(108,94)]) (.tip 6 [(60,25),(270,731),(108,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(60,736),(270,756),(108,94)]) (.tip 6 [(120,730),(210,756),(108,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(228,730)]) (.tip 6 [(60,25),(270,731)])) (.tip 6 [(270,756)]) null)) null (.tip 6 [(60,736),(270,96),(108,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(60,736),(270,756),(108,94)]) (.tip 6 [(120,736),(108,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(120,736),(210,19),(108,94)]) (.tip 6 [(120,672),(108,94)]) null) null null (.tip 6 [(270,727),(108,94)])) (.tip 6 [(270,162),(108,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨731968,0,0,687377⟩ (.tip 6 [(270,162),(108,94)]) null null (.tip 6 [(270,162),(108,94)])) null null (.tip 6 [(222,162),(108,72)])) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 1 ⟨0,0,711500,725286⟩ null null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(168,145),(162,744),(108,732)]) (.tip 6 [(228,145),(108,93)]) null null) (.tip 6 [(162,744),(108,93)])) (.cut 77 ⟨0,733044,691141,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(60,145),(270,77)]) (.tip 6 [(228,145),(108,93)]) null null) (.tip 6 [(168,84),(162,150),(108,93)]) null) null) (.cut 94 ⟨727178,0,0,699734⟩ (.tip 6 [(120,145),(108,94)]) null null (.tip 6 [(108,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(60,84),(270,752)]) (.tip 6 [(168,84),(162,705),(108,93)]) null null) null) null))

private theorem validNarrow20606672 : ProductTree.inspect HighTotal.rows
    ⟨18,45,55,38⟩ 111913239 ⟨800899,820199,833899,844599⟩ tNarrow20606672 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedNarrow20606672 : blockedThree 2 n j gNarrow20606672 :=
  rejectThree hij hj hbad hr 2 gNarrow20606672 Narrow20606672.sample wNarrow20606672 71001827 111913239
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validNarrow20606672)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Narrow20606672.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
