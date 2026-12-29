module

public import Erdos699.EightJetMirror
public import Erdos699.EightJetExampleCBase
public import Erdos699.EightClippedPrice
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # A degree fifty score inequality excludes two reflected 26-point layouts -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SampleC
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
open JetCover.LineReduction.ExampleC
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

def layout (flip : Bool) : Mask
  | 2 => {0,2}
  | 5 => if flip then {3,4} else {1,2}
  | 6 => {1,2,3,4,5}
  | 7 => if flip then {1,2,3,4,5} else {2,3,4,5,6}
  | t => range (t+1)

private def pattern (flip : Bool) : Plan := if flip then ⟨[23,18,16,19,15,11,13,12],[6,4,3,2],[6,3,4,0]⟩ else ⟨[23,18,16,19,15,11,13,12],[6,3,4,0],[6,4,3,2]⟩

private def sites (flip : Bool) : Sites := if flip then mirrored sample else sample

private theorem fits (flip : Bool) : (pattern flip).fitsSites (layout flip) (sites flip) := by
  cases flip <;> decide +kernel

private def null : ProductTree.Branch := .tip 1 []

private def tree : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 732 ⟨672224,712606,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 172 ⟨0,0,574370,830095⟩ null null (.tip 6 [(30,233),(42,229),(66,273)]) (.tip 6 [(30,758),(42,183),(66,207)])) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(96,236),(42,170),(66,93)]) (.tip 6 [(30,236),(42,183),(66,207)]) null)) (.tip 6 [(30,758),(66,94)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(30,736),(66,94)]) (.tip 6 [(96,730),(42,62)])) (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 86 ⟨0,0,803520,670891⟩ null null (.tip 6 [(96,717),(42,79)]) (.tip 6 [(96,86),(42,76)])) null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(96,717),(42,74)]) (.tip 6 [(72,79),(66,75)])) null) (.cut 70 ⟨700330,0,819716,0⟩ (.tip 6 [(96,89),(42,653)]) null (.tip 6 [(72,706),(66,75)]) null))) null (.cut 741 ⟨732035,0,0,687310⟩ (.tip 6 [(30,736),(66,94)]) null null (.tip 6 [(66,94)])) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(96,145),(42,91),(66,8)]) (.tip 6 [(30,145),(66,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(96,166),(42,719)]) (.tip 6 [(30,166),(108,719)]) null) (.cut 94 ⟨724901,0,0,702011⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.tip 6 [(96,166),(66,9)]) (.tip 6 [(96,29),(66,9)])) null null (.tip 6 [(66,94)])) null null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 94 ⟨727870,0,0,699042⟩ (.tip 6 [(30,30),(66,94)]) null null (.tip 6 [(66,94)])) (.cut 94 ⟨729831,0,0,697082⟩ (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(96,736),(42,17)]) null null (.tip 6 [(108,17),(66,94)])) null null (.tip 6 [(108,17),(66,94)]))) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(96,30),(42,0),(66,34)]) (.tip 6 [(108,719)]) null) (.cut 94 ⟨727870,0,0,699042⟩ (.tip 6 [(30,30),(108,0),(66,94)]) null null (.tip 6 [(108,0),(66,94)])) null null) null))) (.cut 760 ⟨0,675235,754871,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(30,730),(66,94)]) (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(108,731),(30,74)]) null (.tip 6 [(66,94)]) null)) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(30,736),(108,756),(66,94)]) (.tip 6 [(30,730),(108,756),(66,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(96,730)]) (.tip 6 [(30,25),(108,731)])) (.tip 6 [(108,756)]) null)) null (.tip 6 [(30,736),(108,96),(66,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(30,736),(108,756),(66,94)]) (.tip 6 [(30,736),(66,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 741 ⟨731362,0,0,687983⟩ (.tip 6 [(30,736),(108,727),(66,94)]) null null (.tip 6 [(108,727),(66,94)])) (.tip 6 [(108,162),(66,94)]) null) null) null)) null (.cut 52 ⟨732125,0,0,686036⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(96,145),(42,91),(66,8)]) (.tip 6 [(30,145),(66,94)]) null null) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(96,166),(42,719),(66,9)]) null null (.tip 6 [(108,719),(66,94)])) (.cut 4 ⟨0,0,728000,716957⟩ null null (.tip 6 [(30,29),(108,719),(66,94)]) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(96,30),(42,0),(66,34)]) (.tip 6 [(30,30),(108,0),(66,94)]) null null))) (.tip 6 [(30,166),(108,719),(66,94)]) null)) null null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 94 ⟨750184,0,0,676728⟩ (.tip 6 [(108,162),(66,94)]) null null (.tip 6 [(72,162),(66,72)])) null (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(108,91),(66,94)]) null null (.tip 6 [(72,91),(66,677)])) null)) null) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 34 ⟨716000,700885,0,0⟩ (.cut 744 ⟨0,715344,703513,0⟩ null (.tip 6 [(96,145),(42,744),(66,93)]) (.tip 6 [(96,145),(42,150),(66,93)]) null) (.cut 741 ⟨732035,0,0,687310⟩ (.tip 6 [(30,145),(66,94)]) null null (.tip 6 [(66,94)])) null null) (.cut 138 ⟨668144,738750,0,0⟩ (.tip 6 [(30,84),(108,752)]) (.tip 6 [(96,84),(66,93)]) null null) null) null))

private theorem valid :
    ProductTree.inspect HighTotal.rows ⟨11,18,23,16⟩ 48858847 ⟨800899,820199,833899,844599⟩ tree = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem deny_of_cap (flip : Bool) (hm : ∀ t < 8, strongMarks n j t = layout flip t)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (sample.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ 1000000*50+1827) :
    False := by
  have hs : ((sites flip).map fun u => u.2.2 * score n j (u.1,u.2.1)).sum ≤ 50001827 := by
    cases flip
    · exact hc j hij.le (by omega)
    rw [sites, ite_eq_left rfl, mirrored_sum hij hj sample (by decide +kernel)]
    exact hc (n-j) (by omega) (by omega)
  have hl := sites_cap hij hj hbad hr (pattern flip) (layout flip) (sites flip) hm (fits flip) hs
  have hu := ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid
  have ht : 48858847 ≤ (pattern flip).demand 50001827 ((pattern flip).fee (layout flip)) := by
    cases flip <;> decide +kernel
  cases flip <;> exact (Nat.not_le_of_lt hu) (ht.trans hl)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SampleC
