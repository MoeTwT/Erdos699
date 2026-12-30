module

public import Erdos699.EightJetPairs
public import Erdos699.EightJetNear12
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Simultaneous weak positions at (1,0) and (2,2) and their reflections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

private def null2 : ProductTree.Branch := .tip 1 []

private def tree2 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null2 null2 (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null2 null2 (.cut 215 ⟨627707,796410,0,816685⟩ (.cut 226 ⟨0,812546,566839,0⟩ null2 (.cut 172 ⟨0,0,574974,829491⟩ null2 null2 (.cut 219 ⟨614550,780010,0,835378⟩ (.tip 6 [(78,233),(174,224),(84,249)]) (.tip 6 [(78,233),(84,127)]) null2 (.tip 6 [(162,133),(96,224)])) (.cut 745 ⟨0,0,579059,820888⟩ null2 null2 (.tip 6 [(81,165),(177,148),(81,208)]) (.tip 6 [(81,747),(177,148),(81,217)]))) (.cut 249 ⟨609374,812293,0,836683⟩ (.tip 6 [(78,135),(174,81),(84,248)]) (.tip 6 [(78,135),(84,249)]) null2 (.tip 6 [(174,81),(84,213)])) null2) (.cut 202 ⟨620755,787097,0,827774⟩ (.tip 6 [(162,118)]) (.cut 172 ⟨0,0,574974,829491⟩ null2 null2 (.tip 6 [(78,233),(84,127)]) (.tip 6 [(162,758),(84,114)])) null2 (.cut 745 ⟨0,0,579143,820804⟩ null2 null2 (.tip 6 [(78,745),(84,208)]) (.tip 6 [(162,747),(84,114)]))) null2 (.cut 224 ⟨0,811212,569041,0⟩ null2 (.cut 484 ⟨655093,800488,0,0⟩ (.cut 196 ⟨634103,804025,0,807577⟩ (.tip 6 [(81,747),(177,148),(81,199)]) (.tip 6 [(78,747),(84,199)]) null2 (.tip 6 [(174,148),(84,204)])) (.tip 6 [(162,747),(84,114)]) null2 null2) (.tip 6 [(174,229),(84,207)]) null2)) (.cut 725 ⟨0,801142,585606,0⟩ null2 (.cut 164 ⟨0,0,595315,790240⟩ null2 null2 (.cut 489 ⟨655998,796415,0,0⟩ (.tip 6 [(162,236),(96,170),(84,484)]) (.tip 6 [(162,236),(84,114)]) null2 null2) (.cut 90 ⟨0,0,599472,775685⟩ null2 null2 (.tip 6 [(162,164),(96,170),(84,114)]) (.tip 6 [(162,90),(96,170),(84,114)]))) (.cut 224 ⟨0,811212,569041,0⟩ null2 (.cut 484 ⟨655093,800488,0,0⟩ (.cut 175 ⟨0,807568,581962,0⟩ null2 (.tip 6 [(78,747),(174,725),(84,265)]) (.tip 6 [(174,148),(84,265)]) null2) (.tip 6 [(162,747),(84,114)]) null2 null2) (.tip 6 [(174,229),(84,207)]) null2) null2)) (.cut 93 ⟨706828,709872,0,0⟩ (.tip 6 [(162,758),(84,93)]) (.tip 6 [(78,758),(84,94)]) null2 null2) null2 null2) (.cut 92 ⟨0,706556,713853,0⟩ null2 (.cut 670 ⟨0,647666,778285,0⟩ null2 (.cut 26 ⟨0,0,771000,685173⟩ null2 null2 (.cut 94 ⟨729355,0,0,697557⟩ (.tip 6 [(162,730)]) null2 null2 (.tip 6 [(78,730),(84,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null2 null2 (.cut 86 ⟨0,0,804114,670297⟩ null2 null2 (.tip 6 [(162,717),(12,79),(84,75)]) (.tip 6 [(162,86),(12,79),(84,75)])) (.cut 78 ⟨0,635933,818948,0⟩ null2 (.tip 6 [(162,89),(12,653),(84,75)]) (.tip 6 [(162,706),(12,79),(84,75)]) null2)) null2 (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(174,670),(84,74)]) null2 (.tip 6 [(84,72)]) null2) null2)) (.cut 21 ⟨0,680058,748500,0⟩ null2 (.cut 672 ⟨0,0,736338,703497⟩ null2 null2 (.cut 94 ⟨729355,0,0,697557⟩ (.tip 6 [(78,736),(84,94)]) null2 null2 (.tip 6 [(84,94)])) (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null2 (.cut 24 ⟨0,0,768500,686663⟩ null2 null2 (.cut 23 ⟨0,0,762000,692025⟩ null2 null2 (.tip 6 [(78,730),(84,94)]) (.tip 6 [(78,730),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(258,731)]) null2 (.tip 6 [(84,94)]) null2)) (.cut 756 ⟨0,673996,757182,0⟩ null2 (.tip 6 [(78,730),(180,756),(84,94)]) (.tip 6 [(258,756),(84,94)]) null2) null2) null2 (.cut 94 ⟨749874,0,0,677039⟩ (.tip 6 [(78,736),(84,94)]) null2 null2 (.tip 6 [(84,72)])) null2)) (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null2 null2 (.cut 1 ⟨0,0,711500,725286⟩ null2 null2 (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(162,145)]) (.tip 6 [(78,145),(84,94)]) null2 null2) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 110 ⟨0,702002,720946,0⟩ null2 (.tip 6 [(258,719)]) (.cut 719 ⟨0,703212,720307,0⟩ null2 (.tip 6 [(258,719)]) (.tip 6 [(258,91)]) null2) null2) (.cut 2 ⟨0,0,724000,721749⟩ null2 null2 (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(162,166),(96,719),(84,34)]) (.tip 6 [(78,166),(84,94)]) null2 null2) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(258,719)]) (.tip 6 [(78,28),(84,94)]) null2 null2)) null2 null2)) (.cut 719 ⟨0,701050,722469,0⟩ null2 (.cut 32 ⟨0,0,730500,714919⟩ null2 null2 (.cut 4 ⟨0,0,728000,716957⟩ null2 null2 (.cut 35 ⟨721000,699673,0,0⟩ (.cut 29 ⟨0,0,727500,717437⟩ null2 null2 (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(258,719)]) (.tip 6 []) null2 null2) (.tip 6 [(174,719),(84,34)])) (.cut 29 ⟨0,0,727500,717437⟩ null2 null2 (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 []) (.tip 6 [(84,94)]) null2 null2) (.tip 6 [(84,94)])) null2 null2) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 31 ⟨0,0,729500,715668⟩ null2 null2 (.cut 30 ⟨0,0,729000,716075⟩ null2 null2 (.tip 6 [(174,719),(84,34)]) (.tip 6 [(174,719),(84,34)])) (.cut 15 ⟨0,698935,730000,0⟩ null2 (.tip 6 []) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(258,719)]) (.tip 6 []) null2 null2) null2)) (.cut 31 ⟨0,0,729500,715668⟩ null2 null2 (.cut 30 ⟨0,0,729000,716075⟩ null2 null2 (.tip 6 [(84,94)]) (.tip 6 [(84,94)])) (.cut 15 ⟨0,698935,730000,0⟩ null2 (.tip 6 [(84,94)]) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 []) (.tip 6 [(84,94)]) null2 null2) null2)) null2 null2)) (.cut 672 ⟨0,0,736338,703497⟩ null2 null2 (.cut 17 ⟨0,695395,732500,0⟩ null2 (.cut 33 ⟨0,0,733500,713114⟩ null2 null2 (.tip 6 [(78,5),(84,94)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(162,736)]) null2 null2 (.tip 6 [(84,94)]))) (.cut 0 ⟨0,698121,730500,0⟩ null2 (.cut 16 ⟨0,697367,731000,0⟩ null2 (.tip 6 [(84,94)]) (.tip 6 [(84,94)]) null2) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null2 (.tip 6 []) (.tip 6 [(174,719),(84,34)]) null2) (.cut 15 ⟨0,698935,730000,0⟩ null2 (.tip 6 [(84,94)]) (.tip 6 [(84,94)]) null2) null2 null2) null2) null2) (.cut 19 ⟨0,688280,742500,0⟩ null2 (.tip 6 [(78,736),(180,20),(84,94)]) (.cut 18 ⟨0,691581,736500,0⟩ null2 (.tip 6 [(78,736),(84,94)]) (.cut 17 ⟨0,695395,732500,0⟩ null2 (.tip 6 [(78,672),(84,94)]) (.tip 6 [(258,0),(84,94)]) null2) null2) null2))) (.tip 6 [(258,719),(84,94)]) null2)) null2 null2 (.cut 686 ⟨773745,0,721698,0⟩ (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null2 (.tip 6 [(258,727),(84,94)]) (.tip 6 [(258,162),(84,94)]) null2) null2 (.tip 6 [(258,162),(84,94)]) null2) null2 (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(258,719),(84,94)]) null2 null2 (.tip 6 [(174,719),(84,677)])) null2)) null2) null2) (.cut 720 ⟨0,748768,627337,0⟩ null2 (.cut 8 ⟨715000,701195,0,0⟩ (.cut 658 ⟨0,733839,686149,0⟩ null2 (.cut 744 ⟨0,715344,703513,0⟩ null2 (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(84,145),(174,744),(84,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null2 null2 (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(162,145),(84,93)]) (.tip 6 [(162,145),(84,93)]) null2 null2) (.tip 6 [(174,91),(84,93)])) null2 null2) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(258,77)]) (.tip 6 [(162,145),(84,93)]) null2 null2) null2) (.tip 6 [(84,84),(174,658),(84,93)]) null2) (.cut 94 ⟨729355,0,0,697557⟩ (.tip 6 [(78,145),(84,94)]) null2 null2 (.tip 6 [(84,94)])) null2 null2) (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(258,752)]) (.tip 6 [(84,84),(174,705),(84,93)]) null2 null2) null2) null2))

private def plan2 (u : Bool) : Plan :=
  if u then ⟨[43, 43, 27, 30, 24, 14, 17, 15],[16, 9, 7, 3],[14, 12, 6, 3]⟩
  else ⟨[43, 43, 27, 30, 24, 14, 17, 15],[14, 12, 6, 3],[16, 9, 7, 3]⟩

private theorem valid2 : ProductTree.inspect HighTotal.rows
    ⟨14,43,43,27⟩ 90945903 ⟨800899,820199,833899,844599⟩ tree2 = true := by
  decide +kernel

theorem pair2 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∀ u : Bool, (if u then 1 else 0) ∈ strongMarks n j 1 ∨
      (if u then 0 else 2) ∈ strongMarks n j 2 :=
  force_pair hij hj hbad hr (fun u => (1,if u then 1 else 0))
    (fun u => (2,if u then 0 else 2)) Near12.sample plan2 52001827 90945903
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid2)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Near12.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.NearRows
