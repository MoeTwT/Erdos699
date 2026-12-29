module

public import Erdos699.EightJetMirror
public import Erdos699.EightJetCenterSeven
public import Erdos699.EightJetCoverSites
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Both central grid points on the seventh row are strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralSeven
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
open JetCover.LineReduction.CenterSeven
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000


private def column (flip : Bool) := if flip then 4 else 3

private def layout (flip : Bool) (t : ℕ) :=
  if t = 7 then (range (t+1)).erase (column flip) else range (t+1)

private def pattern (flip : Bool) : Plan :=
  if flip then ⟨[39,31,26,26,21,14,15,15],[16,13,9,6],[15,11,8,1]⟩
  else ⟨[39,31,26,26,21,14,15,15],[15,11,8,1],[16,13,9,6]⟩

private def sites (flip : Bool) : Sites := if flip then mirrored sample else sample

private theorem fits (flip : Bool) : (pattern flip).fitsSites (layout flip) (sites flip) := by
  cases flip <;> decide +kernel

private def null : ProductTree.Branch := .tip 1 []

private def tree : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574623,829842⟩ null null (.tip 6 [(72,233),(102,183),(84,273)]) (.tip 6 [(72,758),(102,183),(84,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(156,236),(78,170),(84,114)]) (.tip 6 [(72,236),(102,183),(84,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(156,758),(84,93)]) (.tip 6 [(72,758),(84,94)]) null null) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(72,736),(84,94)]) (.tip 6 [(72,730),(84,94)])) (.cut 74 ⟨724872,0,774907,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.cut 717 ⟨0,0,791623,676616⟩ null null (.tip 6 [(156,726),(78,61)]) (.tip 6 [(150,79),(84,75)])) (.cut 76 ⟨706660,0,806918,0⟩ (.tip 6 [(156,86),(78,79)]) null (.tip 6 [(150,86),(84,75)]) null)) (.cut 70 ⟨698608,0,821438,0⟩ (.tip 6 [(156,89),(78,653)]) null (.tip 6 [(150,706),(84,75)]) null)) null (.cut 794 ⟨746000,0,755586,0⟩ (.tip 6 [(72,730),(84,94)]) null (.tip 6 [(84,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(156,145),(78,91),(84,8)]) (.tip 6 [(72,145),(84,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(72,166),(162,719),(84,94)]) (.tip 6 [(48,28),(186,719),(84,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,29),(102,719),(84,34)]) (.tip 6 [(72,29),(84,94)]) null null)) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(48,166),(186,719)]) (.tip 6 [(72,166),(84,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(72,30),(84,94)]) (.tip 6 [(84,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(72,736),(84,94)]) (.tip 6 [(84,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(48,30),(186,0)]) (.tip 6 [(132,30),(102,719),(84,34)]) null) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(72,30),(84,94)]) (.tip 6 [(48,32),(186,0),(84,94)])) null null) (.tip 6 [(186,719),(84,94)]) null) null))) null null (.cut 686 ⟨773745,0,721698,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(186,162),(84,94)]) null null (.tip 6 [(150,162),(84,72)])) null (.tip 6 [(186,719),(84,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,675449,754657,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(72,730),(84,94)]) (.tip 6 [(48,25),(186,731),(84,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(48,736),(186,756),(84,94)]) (.tip 6 [(72,730),(162,756),(84,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(156,730)]) (.tip 6 [(48,26),(186,731)])) (.tip 6 [(186,756)]) null)) null (.tip 6 [(48,736),(186,96),(84,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(48,736),(186,756),(84,94)]) (.tip 6 [(72,736),(84,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(72,736),(162,19),(84,94)]) (.tip 6 [(72,672),(84,94)]) null) null null (.tip 6 [(186,727),(84,94)])) (.tip 6 [(186,162),(84,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨733401,0,0,685944⟩ (.tip 6 [(186,162),(84,94)]) null null (.tip 6 [(186,162),(84,94)])) null null (.cut 686 ⟨774177,0,721266,0⟩ (.tip 6 [(150,162),(84,72)]) null (.tip 6 [(150,719),(84,677)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(132,145),(102,744),(84,732)]) (.tip 6 [(156,145),(78,91),(84,93)]) null null) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(48,145),(186,150)]) (.tip 6 [(156,145),(84,93)]) null null) null) (.cut 94 ⟨730283,0,0,696631⟩ (.tip 6 [(72,145),(84,94)]) null null (.tip 6 [(84,94)])) null null) (.cut 491 ⟨664000,754465,0,0⟩ (.tip 6 [(48,84),(186,752)]) (.tip 6 [(132,84),(102,705),(84,93)]) null null) null) null))

private theorem valid :
    ProductTree.inspect HighTotal.rows ⟨14,31,39,26⟩ 78968145 ⟨800899,820199,833899,844599⟩ tree = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr


private theorem central (flip : Bool) : column flip ∈ strongMarks n j 7 := by
  by_contra h
  have hu (t : ℕ) (_ : t < 8) : layout flip t ⊆ range (t+1) := by
    unfold layout
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hm (t : ℕ) (ht : t < 8) : strongMarks n j t ⊆ layout flip t := by
    intro s hs
    have hh := strong_sub_grid hij hj hbad ht hs
    by_cases he : t = 7
    · subst t
      exact mem_erase.mpr ⟨fun h' => h (h' ▸ hs),hh⟩
    simpa [layout, he] using hh
  have hc (l : ℕ) (hl : 8 ≤ l) (hln : l ≤ n) :=
    CenterSeven.bound hl hln (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
  have hs : ((sites flip).map fun u => u.2.2 * score n j (u.1,u.2.1)).sum ≤ 29001827 := by
    cases flip
    · exact hc j hij.le (by omega)
    rw [sites, ite_eq_left rfl, mirrored_sum hij hj sample (by decide +kernel)]
    exact hc (n-j) (by omega) (by omega)
  have hl := cover_sites hij hj hbad hr (pattern flip) (layout flip) (sites flip)
    hu hm (fits flip) hs
  have hx := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid
  have ht : 78968145 ≤ (pattern flip).demand 29001827 ((pattern flip).fee (layout flip)) := by
    cases flip <;> decide +kernel
  cases flip <;> exact (Nat.not_le_of_lt hx) (ht.trans hl)

theorem both : 3 ∈ strongMarks n j 7 ∧ 4 ∈ strongMarks n j 7 :=
  ⟨central hij hj hbad hr false, central hij hj hbad hr true⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.CentralSeven
