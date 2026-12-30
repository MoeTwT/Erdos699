module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetNear11
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Simultaneous weak positions at (1,0) and (2,1) and their reflections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null1 : ProductTree.Branch := .tip 1 []

private def tree1 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null1 null1 (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null1 null1 (.cut 215 ⟨627707,796410,0,816685⟩ (.cut 745 ⟨0,0,578999,820948⟩ null1 null1 (.cut 226 ⟨0,812546,566839,0⟩ null1 (.cut 132 ⟨0,0,572313,834412⟩ null1 null1 (.cut 712 ⟨0,0,569396,840154⟩ null1 null1 (.tip 6 [(72,158),(120,224),(54,249)]) (.tip 6 [(72,133),(120,224),(54,218)])) (.cut 172 ⟨0,0,575454,829011⟩ null1 null1 (.tip 6 [(72,133),(120,224),(54,213)]) (.tip 6 [(66,165),(126,148),(54,208)]))) (.cut 249 ⟨609332,812293,0,836725⟩ (.tip 6 [(66,135),(126,81),(54,248)]) (.tip 6 [(72,135),(54,249)]) null1 (.tip 6 [(126,81),(54,213)])) null1) (.cut 224 ⟨0,811212,569041,0⟩ null1 (.tip 6 [(72,747),(120,148),(54,217)]) (.tip 6 [(180,229)]) null1)) (.cut 202 ⟨620755,787097,0,827774⟩ (.tip 6 [(126,118)]) (.tip 6 [(126,118),(54,114)]) null1 (.tip 6 [(126,758),(54,114)])) null1 (.cut 224 ⟨0,811212,569041,0⟩ null1 (.cut 196 ⟨634103,804025,0,807577⟩ (.tip 6 [(72,747),(120,148),(54,199)]) (.tip 6 [(72,747),(54,199)]) null1 (.cut 483 ⟨654188,805988,0,0⟩ (.tip 6 [(126,148),(54,204)]) (.tip 6 [(54,265)]) null1 null1)) (.tip 6 [(126,229),(54,207)]) null1)) (.cut 725 ⟨0,801142,585606,0⟩ null1 (.cut 164 ⟨0,0,595315,790240⟩ null1 null1 (.cut 488 ⟨655719,797577,0,0⟩ (.tip 6 [(126,236),(66,170),(54,484)]) (.tip 6 [(126,236),(54,114)]) null1 null1) (.cut 90 ⟨0,0,599472,775685⟩ null1 null1 (.tip 6 [(126,164),(66,170),(54,114)]) (.tip 6 [(126,90),(66,170),(54,114)]))) (.cut 224 ⟨0,811212,569041,0⟩ null1 (.cut 483 ⟨654188,805988,0,0⟩ (.tip 6 [(66,747),(126,148),(54,265)]) (.tip 6 [(66,747),(126,725),(54,265)]) null1 null1) (.tip 6 [(126,229),(54,207)]) null1) null1)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(126,758),(54,732)]) (.tip 6 [(72,758),(54,94)]) null1 null1) null1 null1) (.cut 92 ⟨0,706556,713853,0⟩ null1 (.cut 670 ⟨0,647457,778495,0⟩ null1 (.cut 26 ⟨0,0,771000,685173⟩ null1 null1 (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(126,730)]) null1 null1 (.tip 6 [(72,730),(54,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null1 null1 (.cut 86 ⟨0,0,803860,670551⟩ null1 null1 (.tip 6 [(126,717),(12,79),(54,75)]) (.tip 6 [(126,86),(12,79),(54,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null1 (.tip 6 [(126,89),(12,653),(54,75)]) (.tip 6 [(126,706),(12,79),(54,75)]) null1)) null1 (.tip 6 [(138,670),(54,72)]) null1)) (.cut 672 ⟨0,0,736338,703497⟩ null1 null1 (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null1 null1 (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(126,145),(66,91)]) (.tip 6 [(72,145),(54,94)]) null1 null1) (.cut 719 ⟨0,701050,722469,0⟩ null1 (.cut 30 ⟨0,0,729000,716075⟩ null1 null1 (.cut 3 ⟨0,0,725500,719662⟩ null1 null1 (.cut 2 ⟨0,0,724000,721749⟩ null1 null1 (.tip 6 [(72,166),(120,719),(54,94)]) (.tip 6 [(12,28),(180,719),(54,94)])) (.cut 29 ⟨0,0,727500,717437⟩ null1 null1 (.tip 6 [(180,719),(54,94)]) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(66,4),(126,719),(54,34)]) (.tip 6 [(72,4),(54,94)]) null1 null1))) (.cut 17 ⟨0,695395,732500,0⟩ null1 (.cut 33 ⟨0,0,733500,713114⟩ null1 null1 (.tip 6 [(72,5),(54,94)]) (.tip 6 [(72,736),(54,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null1 (.tip 6 [(12,31),(180,16),(54,94)]) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(66,31),(126,15),(54,34)]) (.tip 6 [(12,31),(180,15),(54,94)]) null1 null1) null1) null1)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(12,166),(180,719)]) (.tip 6 [(72,166),(120,719),(54,94)]) null1 null1) null1)) null1 null1 (.cut 72 ⟨769367,0,727470,0⟩ (.tip 6 [(180,162),(54,94)]) null1 (.tip 6 [(180,162),(54,94)]) null1)) (.cut 21 ⟨0,680058,748500,0⟩ null1 (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null1 (.cut 24 ⟨0,0,768500,686663⟩ null1 null1 (.tip 6 [(72,730),(54,94)]) (.tip 6 [(12,25),(180,731),(54,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null1 (.tip 6 [(72,730),(120,756),(54,94)]) (.tip 6 [(12,736),(180,756),(54,94)]) null1) null1) null1 (.tip 6 [(72,736),(54,94)]) null1) (.cut 94 ⟨746661,0,0,680252⟩ (.cut 17 ⟨0,695395,732500,0⟩ null1 (.tip 6 [(12,736),(180,727),(54,94)]) (.tip 6 [(180,162),(54,94)]) null1) null1 null1 (.cut 460 ⟨770000,0,730263,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null1 (.tip 6 [(138,727),(54,72)]) (.tip 6 [(138,162),(54,72)]) null1) null1 (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(180,162),(42,94),(12,72)]) null1 (.tip 6 [(180,719),(54,94)]) null1) null1)) null1)) null1) (.cut 720 ⟨0,748768,627337,0⟩ null1 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null1 (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(66,145),(126,744),(54,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null1 null1 (.tip 6 [(126,145),(54,93)]) (.tip 6 [(126,91),(54,93)])) null1 null1) (.cut 658 ⟨0,733839,686149,0⟩ null1 (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(12,145),(180,77)]) (.tip 6 [(126,145),(54,93)]) null1 null1) (.tip 6 [(66,84),(126,658),(54,93)]) null1) null1) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(126,145),(54,9)]) null1 null1 (.tip 6 [(54,94)])) null1 null1) (.cut 802 ⟨659000,774378,0,0⟩ (.tip 6 [(12,84),(180,752)]) (.tip 6 [(66,84),(126,705),(54,93)]) null1 null1) null1) null1))

private def plan1 (u : Bool) : Plan :=
  if u then ⟨[32, 30, 21, 21, 17, 9, 12, 10],[12, 5, 5, 2],[10, 7, 5, 2]⟩
  else ⟨[32, 30, 21, 21, 17, 9, 12, 10],[10, 7, 5, 2],[12, 5, 5, 2]⟩

private theorem valid1 : ProductTree.inspect HighTotal.rows
    ⟨9,30,32,21⟩ 65948557 ⟨800899,820199,833899,844599⟩ tree1 = true := by
  decide +kernel

theorem pair1 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∀ u : Bool, (if u then 1 else 0) ∈ strongMarks n j 1 ∨
      (if u then 1 else 1) ∈ strongMarks n j 2 :=
  force_pair hij hj hbad hr (fun u => (1,if u then 1 else 0))
    (fun u => (2,if u then 1 else 1)) Near11.sample plan1 38001827 65948557
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid1)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Near11.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
