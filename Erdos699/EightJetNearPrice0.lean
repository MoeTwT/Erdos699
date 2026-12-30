module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetNear10
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Simultaneous weak positions at (1,0) and (2,0) and their reflections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null0 : ProductTree.Branch := .tip 1 []

private def tree0 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null0 null0 (.cut 301 ⟨668000,739152,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null0 null0 (.cut 215 ⟨627707,796410,0,816685⟩ (.cut 745 ⟨0,0,578999,820948⟩ null0 null0 (.cut 226 ⟨0,812546,566839,0⟩ null0 (.cut 132 ⟨0,0,572190,834535⟩ null0 null0 (.cut 218 ⟨613444,782248,0,837775⟩ (.tip 6 [(78,233),(126,224),(60,249)]) (.tip 6 [(78,233),(60,127)]) null0 (.tip 6 [(78,133),(126,224),(60,218)])) (.cut 172 ⟨0,0,575340,829125⟩ null0 null0 (.cut 172 ⟨0,0,573982,830483⟩ null0 null0 (.tip 6 [(78,132),(126,224),(60,213)]) (.tip 6 [(78,172),(126,224),(60,208)])) (.tip 6 [(72,165),(132,148),(60,208)]))) (.cut 219 ⟨614550,780010,0,835378⟩ (.tip 6 [(72,135),(132,81),(60,247)]) (.tip 6 [(78,135),(60,127)]) null0 (.tip 6 [(132,81),(60,213)])) null0) (.cut 224 ⟨0,811212,569041,0⟩ null0 (.tip 6 [(78,747),(126,148),(60,217)]) (.tip 6 [(192,229)]) null0)) (.cut 202 ⟨620755,787097,0,827774⟩ (.tip 6 [(138,118)]) (.cut 172 ⟨0,0,574536,829929⟩ null0 null0 (.tip 6 [(78,233),(60,127)]) (.tip 6 [(138,758),(60,114)])) null0 (.cut 745 ⟨0,0,579143,820804⟩ null0 null0 (.tip 6 [(78,745),(60,208)]) (.tip 6 [(138,747),(60,114)]))) null0 (.cut 224 ⟨0,811212,569041,0⟩ null0 (.cut 196 ⟨634103,804025,0,807577⟩ (.tip 6 [(78,747),(126,148),(60,199)]) (.cut 487 ⟨655441,798811,0,0⟩ (.tip 6 [(78,747),(60,199)]) (.tip 6 [(138,747),(60,114)]) null0 null0) null0 (.cut 483 ⟨654188,805988,0,0⟩ (.tip 6 [(132,148),(60,204)]) (.tip 6 [(60,265)]) null0 null0)) (.tip 6 [(132,229),(60,207)]) null0)) (.cut 725 ⟨0,801142,585606,0⟩ null0 (.cut 164 ⟨0,0,595315,790240⟩ null0 null0 (.cut 489 ⟨655998,796415,0,0⟩ (.tip 6 [(138,236),(66,170),(60,484)]) (.tip 6 [(138,236),(60,114)]) null0 null0) (.cut 90 ⟨0,0,599472,775685⟩ null0 null0 (.tip 6 [(138,164),(66,170),(60,114)]) (.tip 6 [(138,90),(66,170),(60,114)]))) (.cut 224 ⟨0,811212,569041,0⟩ null0 (.cut 484 ⟨655093,800488,0,0⟩ (.cut 175 ⟨0,807490,582040,0⟩ null0 (.tip 6 [(72,747),(132,725),(60,265)]) (.tip 6 [(132,148),(60,265)]) null0) (.tip 6 [(138,747),(60,114)]) null0 null0) (.tip 6 [(132,229),(60,207)]) null0) null0)) (.cut 93 ⟨706918,709783,0,0⟩ (.tip 6 [(138,758),(60,93)]) (.tip 6 [(78,758),(60,94)]) null0 null0) null0 null0) (.cut 92 ⟨0,706556,713853,0⟩ null0 (.cut 670 ⟨0,647569,778383,0⟩ null0 (.cut 26 ⟨0,0,771000,685173⟩ null0 null0 (.cut 94 ⟨725180,0,0,701734⟩ (.tip 6 [(138,730)]) null0 null0 (.tip 6 [(78,730),(60,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null0 null0 (.cut 86 ⟨0,0,803127,671284⟩ null0 null0 (.tip 6 [(138,717),(6,79),(60,75)]) (.tip 6 [(138,86),(6,79),(60,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null0 (.tip 6 [(138,89),(6,653),(60,75)]) (.tip 6 [(138,706),(6,79),(60,75)]) null0)) null0 (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(144,670),(60,74)]) null0 (.tip 6 [(60,72)]) null0) null0)) (.cut 672 ⟨0,0,736338,703497⟩ null0 null0 (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null0 null0 (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(138,145),(66,91)]) (.tip 6 [(78,145),(60,94)]) null0 null0) (.cut 719 ⟨0,701050,722469,0⟩ null0 (.cut 30 ⟨0,0,729000,716075⟩ null0 null0 (.cut 3 ⟨0,0,725500,719662⟩ null0 null0 (.cut 2 ⟨0,0,724000,721749⟩ null0 null0 (.tip 6 [(78,166),(126,719),(60,94)]) (.tip 6 [(12,28),(192,719),(60,94)])) (.cut 29 ⟨0,0,727500,717437⟩ null0 null0 (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,719),(60,34)]) (.tip 6 [(60,94)]) null0 null0) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(72,4),(132,719),(60,34)]) (.tip 6 [(78,4),(60,94)]) null0 null0))) (.cut 17 ⟨0,695395,732500,0⟩ null0 (.cut 33 ⟨0,0,733500,713114⟩ null0 null0 (.tip 6 [(78,5),(60,94)]) (.tip 6 [(78,736),(60,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null0 (.cut 32 ⟨0,0,730500,714919⟩ null0 null0 (.tip 6 [(78,31),(60,94)]) (.tip 6 [(192,16),(60,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(72,31),(132,15),(60,34)]) (.tip 6 [(12,31),(192,15),(60,94)]) null0 null0) null0) null0)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(12,166),(192,719)]) (.tip 6 [(78,166),(126,719),(60,94)]) null0 null0) null0)) null0 null0 (.cut 72 ⟨769681,0,727156,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(192,162)]) (.tip 6 [(192,0),(60,94)]) null0 null0) null0 (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(192,162),(60,94)]) null0 null0 (.tip 6 [(192,162),(48,13),(12,677)])) null0)) (.cut 21 ⟨0,680058,748500,0⟩ null0 (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null0 (.cut 24 ⟨0,0,768500,686663⟩ null0 null0 (.tip 6 [(78,730),(60,94)]) (.tip 6 [(12,25),(192,731),(60,94)])) (.cut 756 ⟨0,673996,757182,0⟩ null0 (.tip 6 [(78,730),(126,756),(60,94)]) (.tip 6 [(12,736),(192,756),(60,94)]) null0) null0) null0 (.cut 94 ⟨746896,0,0,680017⟩ (.tip 6 [(78,736),(60,94)]) null0 null0 (.tip 6 [(60,72)])) null0) (.cut 94 ⟨746896,0,0,680017⟩ (.cut 17 ⟨0,695395,732500,0⟩ null0 (.tip 6 [(12,736),(192,727),(60,94)]) (.tip 6 [(192,162),(60,94)]) null0) null0 null0 (.cut 460 ⟨770000,0,730263,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null0 (.tip 6 [(144,727),(60,72)]) (.tip 6 [(144,162),(60,72)]) null0) null0 (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(192,162),(48,94),(12,72)]) null0 (.tip 6 [(192,719),(60,94)]) null0) null0)) null0)) null0) (.cut 720 ⟨0,748768,627337,0⟩ null0 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null0 (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(72,145),(132,744),(60,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null0 null0 (.tip 6 [(138,145),(60,93)]) (.tip 6 [(132,91),(60,93)])) null0 null0) (.cut 658 ⟨0,733839,686149,0⟩ null0 (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(12,145),(192,77)]) (.tip 6 [(138,145),(60,93)]) null0 null0) (.tip 6 [(72,84),(132,658),(60,93)]) null0) null0) (.cut 94 ⟨725180,0,0,701734⟩ (.tip 6 [(138,145),(60,9)]) null0 null0 (.tip 6 [(60,94)])) null0 null0) (.cut 802 ⟨659000,774378,0,0⟩ (.tip 6 [(12,84),(192,752)]) (.tip 6 [(72,84),(132,705),(60,93)]) null0 null0) null0) null0))

private def plan0 (u : Bool) : Plan :=
  if u then ⟨[34, 32, 23, 23, 18, 10, 13, 11],[14, 8, 5, 3],[10, 10, 6, 3]⟩
  else ⟨[34, 32, 23, 23, 18, 10, 13, 11],[10, 10, 6, 3],[14, 8, 5, 3]⟩

private theorem valid0 : ProductTree.inspect HighTotal.rows
    ⟨10,32,34,23⟩ 70952415 ⟨800899,820199,833899,844599⟩ tree0 = true := by
  decide +kernel

theorem pair0 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∀ u : Bool, (if u then 1 else 0) ∈ strongMarks n j 1 ∨
      (if u then 2 else 0) ∈ strongMarks n j 2 :=
  force_pair hij hj hbad hr (fun u => (1,if u then 1 else 0))
    (fun u => (2,if u then 2 else 0)) Near10.sample plan0 34001827 70952415
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid0)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Near10.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
