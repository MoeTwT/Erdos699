module

public import Erdos699.EightJetBlend
public import Erdos699.EightJetCenterSix
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The central grid point on the sixth row is strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralSix
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
open JetCover.LineReduction.CenterSix
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000


private def pattern : Plan := ⟨[62, 51, 40, 40, 32, 17, 27, 19],[24, 17, 11, 0],[24, 17, 11, 0]⟩

private def right : Sites := [(0, 0, 7), (1, 0, 5), (1, 1, 5), (2, 0, 3), (2, 1, 3), (2, 2, 2), (3, 0, 8), (3, 1, 6), (3, 2, 6), (3, 3, 8), (4, 0, 4), (4, 1, 7), (4, 2, 5), (4, 3, 8), (4, 4, 4), (5, 0, 0), (5, 1, 0), (5, 2, 3), (5, 3, 3), (5, 4, 0), (5, 5, 0), (6, 0, 1), (6, 1, 5), (6, 2, 8), (6, 4, 8), (6, 5, 5), (6, 6, 2), (7, 0, 0), (7, 1, 1), (7, 2, 4), (7, 3, 10), (7, 4, 9), (7, 5, 4), (7, 6, 1), (7, 7, 0)]

private def total : Sites := [(0, 0, 14), (1, 0, 10), (1, 1, 10), (2, 0, 5), (2, 1, 6), (2, 2, 5), (3, 0, 16), (3, 1, 12), (3, 2, 12), (3, 3, 16), (4, 0, 8), (4, 1, 15), (4, 2, 10), (4, 3, 15), (4, 4, 8), (5, 0, 0), (5, 1, 0), (5, 2, 6), (5, 3, 6), (5, 4, 0), (5, 5, 0), (6, 0, 3), (6, 1, 10), (6, 2, 16), (6, 4, 16), (6, 5, 10), (6, 6, 3), (7, 0, 0), (7, 1, 2), (7, 2, 8), (7, 3, 19), (7, 4, 19), (7, 5, 8), (7, 6, 2), (7, 7, 0)]

private theorem fits : pattern.fitsSites (without 6 3) total := by decide +kernel
private theorem pair : blends total sample right = true := by decide +kernel
private theorem reflected : right.Perm (mirrored sample) := by decide +kernel

private def null : ProductTree.Branch := .tip 1 []

private def tree : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 209 ⟨624184,792481,0,822845⟩ (.cut 172 ⟨0,0,574816,829649⟩ null null (.tip 6 [(138,233),(204,183),(102,273)]) (.tip 6 [(66,758),(306,183)])) (.tip 6 [(240,118),(102,302)]) null (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(138,747),(204,148),(102,207)]) (.tip 6 [(204,229),(102,207)]) null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(240,236),(132,170),(102,302)]) (.tip 6 [(138,236),(204,183),(102,207)]) null)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(240,758),(102,93)]) (.tip 6 [(138,758),(102,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(138,736),(102,94)]) (.tip 6 [(138,730),(102,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,803958,670453⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(240,717),(132,670)]) (.tip 6 [(270,79),(102,75)])) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(240,86),(30,79),(102,75)]) (.tip 6 [(270,79),(102,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(240,89),(30,653),(102,75)]) (.tip 6 [(240,706),(30,79),(102,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(270,670),(102,74)]) null (.tip 6 [(102,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(240,145),(132,91),(102,8)]) (.tip 6 [(138,145),(102,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(138,166),(234,719),(102,94)]) (.tip 6 [(66,28),(306,719),(102,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(168,29),(204,719),(102,34)]) (.tip 6 [(138,29),(102,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(66,166),(306,719)]) (.tip 6 [(138,166),(102,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(138,30),(102,94)]) (.tip 6 [(102,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(240,736)]) null null (.tip 6 [(102,94)])) (.tip 6 [(102,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 15 ⟨0,698935,730000,0⟩ null (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(138,30),(102,94)]) (.tip 6 [(66,32),(306,0),(102,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(204,719),(102,34)]) (.tip 6 [(168,31),(204,719),(102,34)])) (.cut 30 ⟨0,0,729000,716075⟩ null null (.tip 6 [(102,94)]) (.tip 6 [(138,31),(102,94)])) null null) null) (.tip 6 [(306,719),(102,94)]) null) null))) null null (.cut 72 ⟨769193,0,727644,0⟩ (.tip 6 [(306,162),(102,94)]) null (.tip 6 [(306,162),(102,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(138,730),(102,94)]) (.tip 6 [(66,25),(306,731),(102,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(138,730),(102,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(240,730)]) (.tip 6 [(66,26),(306,731)])) null (.tip 6 [(102,94)]) null)) (.cut 756 ⟨0,673996,757182,0⟩ null (.cut 730 ⟨0,0,760282,697733⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(138,736),(234,756),(102,94)]) (.tip 6 [(138,730),(234,756),(102,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(240,730),(132,756)]) null (.tip 6 [(102,94)]) null)) (.tip 6 [(66,736),(306,756),(102,94)]) null) null) null) null (.cut 94 ⟨746525,0,0,680388⟩ (.tip 6 [(138,736),(102,94)]) null null (.tip 6 [(102,72)])) null) (.cut 94 ⟨746525,0,0,680388⟩ (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 19 ⟨0,688280,742500,0⟩ null (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(138,736),(102,94)]) (.tip 6 [(138,736),(102,94)]) null) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(138,736),(102,94)]) (.tip 6 [(138,672),(102,94)]) null) null) (.tip 6 [(306,162),(102,94)]) null) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(306,727),(102,94)]) null (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(306,162),(36,94),(66,72)]) null (.tip 6 [(306,719),(102,94)]) null) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(168,145),(204,744),(102,732)]) (.cut 1 ⟨0,0,711500,725286⟩ null null (.tip 6 [(240,145),(102,93)]) (.tip 6 [(204,91),(102,93)])) null null) (.cut 77 ⟨0,733080,691105,0⟩ null (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(66,145),(306,77)]) (.tip 6 [(240,145),(102,93)]) null null) (.tip 6 [(168,84),(204,150),(102,93)]) null) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(240,145),(102,9)]) null null (.tip 6 [(102,94)])) null null) (.cut 493 ⟨660000,767167,0,0⟩ (.tip 6 [(66,84),(306,752)]) (.tip 6 [(168,84),(204,705),(102,93)]) null null) null) null))

private theorem valid :
    ProductTree.inspect HighTotal.rows ⟨17,51,62,40⟩ 121939258 ⟨800899,820199,833899,844599⟩ tree = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr



theorem central : 3 ∈ strongMarks n j 6 := by
  refine force_mirror (B:=31001827) hij hj hbad hr fits pair reflected (by decide +kernel)
    (fun _ hl hln => CenterSix.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))) ?_
  have hx := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid
  have ht : 121939258 ≤ pattern.demand (2*31001827) (pattern.fee (without 6 3)) := by
    decide +kernel
  exact lt_of_lt_of_le hx ht

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralSix
