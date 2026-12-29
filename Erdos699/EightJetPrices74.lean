module

public import Erdos699.EightJetProjected
public import Erdos699.EightTwinBase
public import Erdos699.EightClippedPrice
public import Erdos699.EightJetExampleD
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Five degree-29 estimates and a degree-32 estimate for the symmetric support -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

namespace FourSeven


def terms : List (Plan × ℕ) :=
  [(⟨[25,18,19,17,14,10,9,9],[8,6,4,2],[8,6,4,2]⟩,54),
   (⟨[16,11,13,11,9,7,6,7],[4,3,2,0],[4,3,0,1]⟩,51),
   (⟨[16,11,13,11,9,7,6,7],[4,3,0,1],[4,3,2,0]⟩,51),
   (⟨[24,15,19,15,12,7,9,9],[8,4,3,2],[7,4,4,2]⟩,43),
   (⟨[15,9,13,10,8,4,5,7],[3,1,1,0],[5,1,1,0]⟩,48)]

def priced (x : Quad) : Prop := ∀ u ∈ terms, let w := u.1
  Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ x < w.demand 29000136 u.2

def layout : Mask
  | 2 => {1}
  | 5 => {2,3}
  | 7 => {2,3,4,5}
  | t => range (t+1)

private def pattern : Plan := ⟨[15,11,14,12,10,7,7,9],[4,3,2,1],[3,3,2,1]⟩

private def null : ProductTree.Branch := .tip 1 []

private def tree0 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 747 ⟨0,0,583374,811972⟩ null null (.cut 172 ⟨0,0,573982,830483⟩ null null (.tip 6 [(54,233),(48,229),(60,273)]) (.tip 6 [(54,172),(48,183),(60,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(114,236),(36,170),(60,93)]) (.tip 6 [(54,747),(48,183),(60,207)]) null)) (.tip 6 [(54,758),(60,94)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(54,145),(96,91),(60,94)]) (.tip 6 [(42,166),(108,719),(60,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(54,736),(96,16),(60,94)]) (.tip 6 [(42,4),(108,162),(60,94)]) null)) null null (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(108,162),(18,94),(42,72)]) null (.tip 6 [(108,719),(60,94)]) null)) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 88 ⟨0,0,811011,658763⟩ null null (.cut 717 ⟨0,0,791091,677149⟩ null null (.tip 6 [(114,730),(36,670)]) (.tip 6 [(114,86),(36,75)])) (.cut 706 ⟨0,0,818809,645023⟩ null null (.tip 6 [(114,706),(36,75)]) (.tip 6 [(114,89),(36,75)]))) null (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(114,730),(36,74)]) null (.tip 6 [(54,736),(60,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(54,730),(96,731),(60,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,730),(36,756)]) null (.tip 6 [(42,736),(108,96),(60,94)]) null) null) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(42,736),(108,756),(60,94)]) (.tip 6 [(42,736),(108,727),(60,94)]) null) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(108,162),(60,94)]) null null (.tip 6 [(90,162),(60,72)])) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(42,145),(108,150)]) (.tip 6 [(54,145),(96,91),(60,94)]) null null) null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,150),(60,93)]) (.tip 6 [(60,94)]) null null)) (.cut 139 ⟨667556,740500,0,0⟩ (.tip 6 [(42,84),(108,752)]) (.tip 6 [(114,84),(60,93)]) null null) null) null))

private theorem valid0 :
    ProductTree.inspect HighTotal.rows ⟨10,18,25,19⟩ 51890574 ⟨800899,820199,833899,844599⟩ tree0 = true := by
  decide +kernel

private def tree1 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 755 ⟨672704,711560,0,0⟩ (.cut 747 ⟨0,0,582699,812647⟩ null null (.cut 132 ⟨0,0,573476,833249⟩ null null (.tip 6 [(36,233),(24,229),(42,273)]) (.tip 6 [(36,172),(24,183),(42,207)])) (.tip 6 [(72,236),(24,183),(36,93),(6,207)])) (.cut 140 ⟨717725,0,0,794750⟩ (.tip 6 [(78,758),(42,93)]) null null (.tip 6 [(36,164),(42,94)])) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(36,145),(60,91),(42,94)]) (.tip 6 [(30,166),(66,719),(42,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(36,736),(60,16),(42,94)]) (.tip 6 [(30,4),(66,162),(42,94)]) null)) null null (.cut 686 ⟨773745,0,721698,0⟩ (.tip 6 [(66,162),(12,94),(30,72)]) null (.tip 6 [(66,719),(42,94)]) null)) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 87 ⟨0,0,808744,664414⟩ null null (.cut 717 ⟨0,0,789080,679159⟩ null null (.tip 6 [(78,730),(18,670)]) (.tip 6 [(78,86),(18,75)])) (.cut 706 ⟨0,0,818443,645390⟩ null null (.tip 6 [(78,706),(18,75)]) (.tip 6 [(78,89),(18,75)]))) null (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(78,730),(18,74)]) null (.tip 6 [(36,736),(42,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(36,730),(60,731),(42,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(78,730),(18,756)]) null (.tip 6 [(30,736),(66,96),(42,94)]) null) null) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(30,736),(66,756),(42,94)]) (.tip 6 [(30,736),(66,727),(42,94)]) null) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(66,162),(42,94)]) null null (.tip 6 [(54,162),(42,72)])) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 755 ⟨673043,711221,0,0⟩ (.tip 6 [(30,145),(66,150)]) (.tip 6 [(36,145),(60,91),(42,94)]) null null) null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(24,150),(42,93)]) (.tip 6 [(42,94)]) null null)) (.tip 6 [(30,84),(66,752),(42,94)]) null) null))

private theorem valid1 :
    ProductTree.inspect HighTotal.rows ⟨7,11,16,13⟩ 33897030 ⟨800899,820199,833899,844599⟩ tree1 = true := by
  decide +kernel

private def tree3 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 114 ⟨666231,746800,0,0⟩ (.cut 747 ⟨0,0,582797,812549⟩ null null (.tip 6 [(84,118),(60,183),(30,273)]) (.tip 6 [(84,236),(60,183),(30,207)])) (.cut 141 ⟨713600,0,0,807250⟩ (.tip 6 [(114,758),(42,93)]) null null (.tip 6 [(114,236),(42,93)])) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(72,145),(72,91),(42,94)]) (.tip 6 [(54,166),(90,719),(42,94)])) (.cut 16 ⟨0,697367,731000,0⟩ null (.tip 6 [(72,736),(72,17),(42,94)]) (.tip 6 [(54,4),(90,162),(42,94)]) null)) null null (.tip 6 [(90,162),(42,94)])) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(114,726),(30,670)]) (.tip 6 [(114,86),(30,75)])) (.cut 69 ⟨695948,0,826805,0⟩ (.tip 6 [(114,89),(30,653)]) null (.tip 6 [(114,706),(30,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(114,730),(30,74)]) null (.tip 6 [(72,736),(42,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(72,730),(72,756),(42,94)]) (.tip 6 [(72,730),(72,756),(42,94)])) (.cut 731 ⟨0,662241,771530,0⟩ null (.tip 6 [(54,26),(90,731),(42,94)]) (.tip 6 [(54,26),(90,756),(42,94)]) null)) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(54,736),(90,756),(42,94)]) (.tip 6 [(54,736),(90,727),(42,94)]) null) null) null (.tip 6 [(90,162),(42,94)]) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(96,145),(48,744),(42,93)]) (.tip 6 [(96,84),(48,150),(42,93)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(114,145),(42,9)]) null null (.tip 6 [(42,94)])) null null) (.tip 6 [(54,84),(90,752),(42,94)]) null) null))

private theorem valid3 :
    ProductTree.inspect HighTotal.rows ⟨7,15,24,19⟩ 46912696 ⟨800899,820199,833899,844599⟩ tree3 = true := by
  decide +kernel

private def tree4 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 493 ⟨660000,767167,0,0⟩ (.cut 747 ⟨0,0,582699,812647⟩ null null (.tip 6 [(57,118),(33,183),(21,273)]) (.tip 6 [(57,236),(33,183),(21,207)])) (.cut 732 ⟨674043,710787,0,0⟩ (.tip 6 [(78,758),(24,93)]) (.tip 6 [(54,758),(24,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(36,736),(54,162),(24,94)]) null null (.tip 6 [(54,162),(24,94)])) (.cut 756 ⟨0,678195,752983,0⟩ null (.tip 6 [(54,730),(36,756),(24,94)]) (.tip 6 [(36,736),(54,727),(24,94)]) null)) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 76 ⟨706331,0,807247,0⟩ (.cut 88 ⟨0,0,811011,658763⟩ null null (.tip 6 [(78,717),(12,79)]) (.tip 6 [(78,89),(12,653)])) null (.cut 61 ⟨720274,0,782027,0⟩ (.tip 6 [(78,717),(12,75)]) null (.tip 6 [(12,26),(54,670),(24,72)]) null) null) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(12,26),(54,731),(24,72)]) (.tip 6 [(54,727),(24,72)]) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(60,145),(30,150),(24,93)]) (.tip 6 [(54,145),(36,91),(24,94)]) null null) (.tip 6 [(36,84),(54,752),(24,94)]) null) null))

private theorem valid4 :
    ProductTree.inspect HighTotal.rows ⟨4,9,15,13⟩ 29903130 ⟨800899,820199,833899,844599⟩ tree4 = true := by
  decide +kernel

private def tree5 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 755 ⟨672704,711560,0,0⟩ (.cut 747 ⟨0,0,582699,812647⟩ null null (.cut 209 ⟨624999,792038,0,822473⟩ (.tip 6 [(54,118),(36,183),(30,273)]) (.tip 6 [(84,118),(42,93)]) null (.cut 481 ⟨654000,807514,0,0⟩ (.tip 6 [(42,746),(24,183),(42,207)]) (.tip 6 [(84,746),(6,175),(42,93)]) null null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(84,236),(6,170),(42,93)]) (.tip 6 [(42,747),(24,183),(42,207)]) null)) (.cut 140 ⟨717725,0,0,794750⟩ (.tip 6 [(84,758),(42,93)]) null null (.tip 6 [(42,164),(42,94)])) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 28 ⟨0,0,724500,721004⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(42,145),(48,91),(42,94)]) (.tip 6 [(24,166),(66,719),(42,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(42,736),(48,16),(42,94)]) (.tip 6 [(24,3),(66,162),(42,94)]) null)) null null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(66,162),(18,94),(24,72)]) null null (.tip 6 [(48,162),(42,72)]))) (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 61 ⟨720274,0,782027,0⟩ (.cut 86 ⟨0,0,803559,670852⟩ null null (.tip 6 [(84,726),(6,75)]) (.cut 661 ⟨0,0,813455,648069⟩ null null (.tip 6 [(48,86),(42,75)]) (.tip 6 [(84,89),(6,75)]))) null (.cut 47 ⟨729987,0,756036,0⟩ (.tip 6 [(84,730),(6,74)]) null (.tip 6 [(42,736),(42,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 730 ⟨0,0,767445,690570⟩ null null (.tip 6 [(42,730),(48,756),(42,94)]) (.tip 6 [(24,730),(66,731),(42,94)])) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(24,736),(66,756),(42,94)]) (.tip 6 [(24,736),(66,727),(42,94)]) null) null) null (.cut 94 ⟨749335,0,0,677578⟩ (.tip 6 [(66,162),(42,94)]) null null (.tip 6 [(48,162),(42,72)])) null) null)) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 755 ⟨673043,711221,0,0⟩ (.tip 6 [(24,145),(66,150)]) (.tip 6 [(42,145),(48,91),(42,94)]) null null) null null (.tip 6 [(24,150),(42,93)])) (.cut 137 ⟨669767,735000,0,0⟩ (.tip 6 [(24,84),(66,752)]) (.tip 6 [(84,84),(42,93)]) null null) null) null))

private theorem valid5 :
    ProductTree.inspect HighTotal.rows ⟨7,11,15,14⟩ 33887285 ⟨800899,820199,833899,844599⟩ tree5 = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem prices : priced (levels n) := by
  have hv := Twin.table hij hj hbad hr
  have hm := (peak_limits hij hj hbad hr).2.1
  have p0 := ProductTree.sound hv hm valid0
  have p1 := ProductTree.sound hv hm valid1
  have p3 := ProductTree.sound hv hm valid3
  have p4 := ProductTree.sound hv hm valid4
  unfold priced terms
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨p0.trans_le (by decide +kernel),
    p1.trans_le (by decide +kernel),
    p1.trans_le (by decide +kernel),
    p3.trans_le (by decide +kernel),
    p4.trans_le (by decide +kernel),fun _ => trivial⟩

theorem symmetric (hm : ∀ t < 8, strongMarks n j t = layout t) : False := by
  have hs := ExampleD.bound hij.le (show j ≤ n by omega)
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
  have hl := sites_cap hij hj hbad hr pattern layout ExampleD.sample hm (by decide +kernel) hs
  have hu := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid5
  have ht : 33887285 ≤ pattern.demand 32001827 (pattern.fee layout) := by decide +kernel
  exact (Nat.not_le_of_lt hu) (ht.trans hl)

end FourSeven
end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
