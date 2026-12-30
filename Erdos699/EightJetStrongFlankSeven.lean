module

public import Erdos699.EightJetBlend
public import Erdos699.EightJetFlankSeven
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # At least one of the two sites next to the center on row seven is strong -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.OuterSeven
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
open JetCover.LineReduction.FlankSeven
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000


private def pattern : Plan := ⟨[78, 65, 50, 55, 44, 27, 32, 33],[30, 23, 12, 9],[30, 23, 12, 9]⟩

private def right : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 4), (2, 1, 2), (2, 2, 4), (3, 0, 8), (3, 1, 10), (3, 2, 10), (3, 3, 8), (4, 0, 7), (4, 1, 6), (4, 2, 10), (4, 3, 6), (4, 4, 7), (5, 0, 0), (5, 1, 2), (5, 2, 3), (5, 3, 3), (5, 4, 2), (5, 5, 0), (6, 0, 1), (6, 1, 4), (6, 2, 10), (6, 3, 7), (6, 4, 10), (6, 5, 5), (6, 6, 1), (7, 0, 2), (7, 1, 5), (7, 3, 12), (7, 4, 12), (7, 6, 5), (7, 7, 1)]

private def total : Sites := [(0, 0, 18), (1, 0, 12), (1, 1, 12), (2, 0, 8), (2, 1, 4), (2, 2, 8), (3, 0, 16), (3, 1, 20), (3, 2, 20), (3, 3, 16), (4, 0, 14), (4, 1, 12), (4, 2, 20), (4, 3, 12), (4, 4, 14), (5, 0, 0), (5, 1, 4), (5, 2, 6), (5, 3, 6), (5, 4, 4), (5, 5, 0), (6, 0, 2), (6, 1, 9), (6, 2, 20), (6, 3, 14), (6, 4, 20), (6, 5, 9), (6, 6, 2), (7, 0, 3), (7, 1, 10), (7, 3, 24), (7, 4, 24), (7, 6, 10), (7, 7, 3)]

private def upper (t : ℕ) : Finset ℕ :=
  if t = 7 then ((range (t+1)).erase 2).erase 5 else range (t+1)

private theorem fits : pattern.fitsSites upper total := by decide +kernel
private theorem pair : blends total sample right = true := by decide +kernel
private theorem reflected : right.Perm (mirrored sample) := by decide +kernel

private def null : ProductTree.Branch := .tip 1 []

private def tree : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 139 ⟨667556,740500,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574853,829612⟩ null null (.cut 225 ⟨0,812542,566854,0⟩ null (.tip 6 [(138,233),(228,224),(162,207)]) (.tip 6 [(138,135),(228,81),(162,273)]) null) (.cut 224 ⟨0,811212,569041,0⟩ null (.tip 6 [(138,758),(228,148),(162,207)]) (.tip 6 [(228,229),(162,207)]) null)) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(300,236),(168,170),(162,114)]) (.tip 6 [(138,236),(228,183),(162,207)]) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(300,758),(162,93)]) (.tip 6 [(138,758),(162,94)]) null null) null null) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 94 ⟨730353,0,0,696559⟩ (.tip 6 [(138,730),(162,94)]) null null (.tip 6 [(138,730),(162,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 86 ⟨0,0,801895,672516⟩ null null (.tip 6 [(300,726),(6,79),(162,75)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(300,86),(6,79),(162,75)]) (.tip 6 [(306,79),(162,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.tip 6 [(300,89),(6,653),(162,75)]) (.tip 6 [(300,706),(6,79),(162,75)]) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(300,730),(6,670),(162,74)]) null (.tip 6 [(162,94)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(300,145),(168,91),(162,8)]) (.tip 6 [(138,145),(162,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(138,166),(330,719),(162,94)]) (.tip 6 [(78,28),(390,719),(162,94)])) (.tip 6 [(78,29),(390,719),(162,94)])) (.cut 34 ⟨716000,700885,0,0⟩ (.tip 6 [(78,166),(390,719)]) (.tip 6 [(138,166),(162,94)]) null null) null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 33 ⟨0,0,733500,713114⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(138,30),(162,94)]) (.tip 6 [(78,5),(390,17),(162,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(138,736),(162,94)]) (.tip 6 [(162,94)]) null)) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(240,30),(228,0),(162,34)]) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(138,30),(162,94)]) (.tip 6 [(78,32),(390,0),(162,94)])) null null) (.tip 6 [(390,719),(162,94)]) null) null))) null null (.cut 686 ⟨773745,0,721698,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(390,162)]) (.tip 6 [(306,0),(162,72)]) null null) null (.tip 6 [(390,719),(162,94)]) null)) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 760 ⟨0,676102,754004,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(138,730),(162,94)]) (.tip 6 [(78,25),(390,731),(162,94)])) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(78,736),(390,756),(162,94)]) (.tip 6 [(138,730),(330,756),(162,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(300,730)]) (.tip 6 [(78,25),(390,731)])) (.tip 6 [(390,756)]) null)) null (.tip 6 [(78,736),(390,96),(162,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(78,736),(390,756),(162,94)]) (.tip 6 [(138,736),(162,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(138,736),(330,19),(162,94)]) (.tip 6 [(138,672),(162,94)]) null) null null (.tip 6 [(390,727),(162,94)])) (.tip 6 [(390,162),(162,94)]) null) null) null) null (.cut 11 ⟨766000,0,0,674494⟩ (.cut 741 ⟨733433,0,0,685911⟩ (.tip 6 [(390,162),(162,94)]) null null (.tip 6 [(390,162),(162,94)])) null null (.cut 686 ⟨773922,0,721521,0⟩ (.tip 6 [(306,162),(162,72)]) null (.tip 6 [(306,719),(162,677)]) null)) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(240,145),(228,744),(162,732)]) (.tip 6 [(300,145),(168,91),(162,93)]) null null) (.cut 77 ⟨0,733169,691016,0⟩ null (.tip 6 [(240,145),(228,77),(162,93)]) (.tip 6 [(240,84),(228,150),(162,93)]) null) null) (.cut 94 ⟨730353,0,0,696559⟩ (.tip 6 [(138,145),(162,94)]) null null (.tip 6 [(162,94)])) null null) (.cut 492 ⟨662000,759645,0,0⟩ (.tip 6 [(78,84),(390,752)]) (.tip 6 [(240,84),(228,705),(162,93)]) null null) null) null))

private theorem valid :
    ProductTree.inspect HighTotal.rows ⟨27,65,78,50⟩ 157908210 ⟨800899,820199,833899,844599⟩ tree = true := by
  decide +kernel

theorem flank {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    2 ∈ strongMarks n j 7 ∨ 5 ∈ strongMarks n j 7 := by
  by_contra h
  have hu (r : ℕ) (_ : r < 8) : upper r ⊆ range (r+1) := by
    unfold upper
    split
    · exact (erase_subset _ _).trans (erase_subset _ _)
    · exact Subset.rfl
  have hm (r : ℕ) (hr : r < 8) : strongMarks n j r ⊆ upper r := by
    intro y hy
    have hh := strong_sub_grid hij hj hbad hr hy
    by_cases he : r = 7
    · subst r
      rw [upper, ite_eq_left rfl]
      exact mem_erase.mpr ⟨fun h' => h (Or.inr (h' ▸ hy)), mem_erase.mpr
        ⟨fun h' => h (Or.inl (h' ▸ hy)), hh⟩⟩
    simpa [upper, he] using hh
  have hs : siteTotal n j total ≤ 2*39001827 :=
    blend_mirrored hij hj pair reflected (by decide +kernel)
      (fun _ hl hln => FlankSeven.bound hl hln
        (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))
  have hx := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid
  have ht : 157908210 ≤ pattern.demand (2*39001827) (pattern.fee upper) := by
    decide +kernel
  exact (Nat.not_le_of_lt hx) (ht.trans
    (cover_sites hij hj hbad hr pattern upper total hu hm fits hs))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.OuterSeven
