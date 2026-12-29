module

public import Erdos699.EightJetBlend
public import Erdos699.EightJetCenterFour
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # The central grid point on the fourth row is strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralFour
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
open JetCover.LineReduction.CenterFour
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000


private def pattern : Plan := ⟨[54, 42, 30, 36, 35, 13, 20, 18],[18, 12, 2, 2],[18, 12, 2, 2]⟩

private def right : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 5), (2, 1, 3), (2, 2, 5), (3, 0, 8), (3, 1, 11), (3, 2, 11), (3, 3, 8), (4, 0, 8), (4, 1, 10), (4, 3, 11), (4, 4, 9), (5, 0, 0), (5, 1, 0), (5, 2, 5), (5, 3, 4), (5, 4, 1), (5, 5, 0), (6, 0, 1), (6, 1, 4), (6, 2, 9), (6, 3, 8), (6, 4, 9), (6, 5, 4), (6, 6, 1), (7, 0, 0), (7, 1, 3), (7, 2, 8), (7, 3, 8), (7, 4, 8), (7, 5, 8), (7, 6, 3), (7, 7, 0)]

private def total : Sites := [(0, 0, 18), (1, 0, 12), (1, 1, 12), (2, 0, 10), (2, 1, 6), (2, 2, 10), (3, 0, 16), (3, 1, 22), (3, 2, 22), (3, 3, 16), (4, 0, 17), (4, 1, 21), (4, 3, 21), (4, 4, 17), (5, 0, 0), (5, 1, 1), (5, 2, 9), (5, 3, 9), (5, 4, 1), (5, 5, 0), (6, 0, 2), (6, 1, 8), (6, 2, 18), (6, 3, 16), (6, 4, 18), (6, 5, 8), (6, 6, 2), (7, 0, 0), (7, 1, 6), (7, 2, 16), (7, 3, 16), (7, 4, 16), (7, 5, 16), (7, 6, 6), (7, 7, 0)]

private theorem fits : pattern.fitsSites (without 4 2) total := by decide +kernel
private theorem pair : blends total sample right = true := by decide +kernel
private theorem reflected : right.Perm (mirrored sample) := by decide +kernel

private def null : ProductTree.Branch := .tip 1 []

private def tree : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 236 ⟨0,0,588808,809746⟩ null null (.tip 6 [(126,758),(198,183),(54,273)]) (.tip 6 [(126,236),(198,183),(54,207)])) (.cut 732 ⟨672224,712606,0,0⟩ (.tip 6 [(180,758),(78,93)]) (.tip 6 [(102,758),(78,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(102,736),(78,94)]) (.tip 6 [(102,730),(78,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(180,717),(144,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 87 ⟨0,0,808744,664414⟩ null null (.tip 6 [(180,86),(66,79),(78,75)]) (.tip 6 [(180,88),(66,79),(78,75)])) (.tip 6 [(246,79),(78,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(180,89),(144,653)]) null (.tip 6 [(180,706),(66,78),(78,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(180,706),(66,78),(78,75)]) (.tip 6 [(246,79),(78,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(246,670),(78,74)]) null (.tip 6 [(78,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(102,145),(222,91),(78,94)]) (.tip 6 [(72,166),(252,719),(78,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.tip 6 [(102,4),(78,94)]) (.tip 6 [(102,736),(222,17),(78,94)])) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(72,4),(252,0),(78,94)]) (.tip 6 [(252,719),(78,94)]) null) null)) null null (.cut 72 ⟨768338,0,728499,0⟩ (.tip 6 [(252,162),(78,94)]) null (.tip 6 [(252,162),(78,94)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(102,730),(78,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(180,730)]) null (.tip 6 [(78,94)]) null)) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 731 ⟨0,662014,771757,0⟩ null (.tip 6 [(252,731),(72,74)]) (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 []) (.tip 6 [(72,26),(252,731)])) null) null (.tip 6 [(78,94)]) null)) (.cut 730 ⟨0,0,760614,697401⟩ null null (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(102,730),(222,756),(78,94)]) (.tip 6 [(72,736),(252,756),(78,94)]) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(102,730),(222,756),(78,94)]) (.tip 6 [(252,756),(78,94)]) null)) null) null (.tip 6 [(102,736),(78,94)]) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(72,736),(252,727),(78,94)]) null null (.tip 6 [(252,727),(78,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(72,672),(252,16),(78,94)]) (.tip 6 [(252,162),(78,94)]) null) null) null (.cut 94 ⟨746841,0,0,680072⟩ (.tip 6 [(252,162),(78,94)]) null null (.tip 6 [(252,162),(6,94),(72,72)])) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(150,145),(174,744),(78,93)]) (.cut 77 ⟨0,732700,691485,0⟩ null (.tip 6 [(150,145),(174,77),(78,93)]) (.tip 6 [(150,84),(174,150),(78,93)]) null) null) (.cut 94 ⟨725104,0,0,701808⟩ (.tip 6 [(180,145),(78,9)]) null null (.tip 6 [(78,94)])) null null) (.tip 6 [(72,84),(252,752),(78,94)]) null) null))

private theorem valid :
    ProductTree.inspect HighTotal.rows ⟨13,42,54,30⟩ 99931730 ⟨800899,820199,833899,844599⟩ tree = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr



theorem central : 2 ∈ strongMarks n j 4 := by
  refine force_mirror (B:=40001827) hij hj hbad hr fits pair reflected (by decide +kernel)
    (fun _ hl hln => CenterFour.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))) ?_
  have hx := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid
  have ht : 99931730 ≤ pattern.demand (2*40001827) (pattern.fee (without 4 2)) := by
    decide +kernel
  exact lt_of_lt_of_le hx ht

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralFour
