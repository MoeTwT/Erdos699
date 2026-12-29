module

public import Erdos699.EightClippedGrid
public import Erdos699.EightHighTotal5102
public import Erdos699.EightTwoProductTree
import all Erdos699.EightHighTotal5102

/-! # Complementary prices for the central twenty-five-point configurations -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025
open PeakBoundary PeakBoundary.HighTotal TwoProductTree
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
private theorem table : ProductTree.Valid HighTotal.rows (levels n) := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact HighTotal.validRows (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

private def null : ProofTree := .tip false 1 []

private def cert0 : ProofTree := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.tip true 6 [(93,118),(99,183),(33,273)]) (.tip false 6 [(552,236),(264,183),(390,93)])) (.tip true 6 [(18,758),(108,94)]) null null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 670 ⟨0,647666,778285,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip false 6 [(552,94)]) (.tip false 6 [(552,730),(264,62)])) (.cut 73 ⟨703789,0,809877,0⟩ (.cut 706 ⟨0,0,812523,651309⟩ null null (.tip false 6 [(552,717),(264,79)]) (.tip false 6 [(552,89),(264,653)])) null (.cut 75 ⟨714352,0,796887,0⟩ (.cut 86 ⟨0,0,801895,672516⟩ null null (.tip false 6 [(552,717),(264,79)]) (.tip false 6 [(552,86),(264,76)])) null (.cut 61 ⟨720274,0,782027,0⟩ (.tip false 6 [(552,717),(264,75)]) null (.tip false 6 [(138,670),(678,74)]) null) null) null)) (.cut 110 ⟨0,701452,721496,0⟩ null (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip false 6 [(552,94),(126,8)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip false 6 [(552,166),(264,719),(390,8)]) null null (.tip false 6 [(654,719),(552,94)]))) (.cut 32 ⟨0,0,730500,714919⟩ null null (.cut 4 ⟨0,0,728000,716957⟩ null null (.tip false 6 [(654,719),(552,94)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip false 6 [(654,719),(552,94)]) null null (.tip false 6 [(654,719),(552,94)]))) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip false 6 [(552,736)]) null null (.tip false 6 [(552,94)])) (.cut 15 ⟨0,698935,730000,0⟩ null (.tip false 6 [(654,0),(552,94)]) (.tip false 6 [(654,719),(552,94)]) null) null))) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip false 6 [(654,756),(552,94),(126,62)]) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip false 6 [(552,730),(264,62)]) (.tip false 6 [(654,756),(552,94),(126,62)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.tip false 6 [(552,730)]) null (.tip false 6 []) null) (.tip false 6 [(654,756),(162,62)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.tip false 6 [(654,731),(162,74)]) (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip false 6 [(678,62)]) (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip false 6 [(678,62)]) (.tip false 6 [(138,731),(678,62)]))) null) (.tip false 6 [(654,756),(162,62)]) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.tip false 6 [(654,756),(552,94)]) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip false 6 [(654,20),(552,94)]) (.tip false 6 [(654,727),(552,94)]) null) null) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 91 ⟨0,706896,713715,0⟩ null (.tip false 6 [(162,145),(654,719)]) (.tip false 6 [(552,145),(654,93)]) null) (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip false 6 [(552,94),(126,9)]) (.tip false 6 [(552,94),(126,9)])) null null) null) null) null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 110 ⟨0,702265,720683,0⟩ null (.cut 32 ⟨0,0,730500,714919⟩ null null (.cut 166 ⟨0,0,722367,723480⟩ null null (.tip false 6 [(162,145),(654,719)]) (.tip false 6 [(162,2),(654,719)])) (.cut 20 ⟨0,684288,745500,0⟩ null (.tip false 6 [(162,736),(654,756)]) (.tip false 6 [(162,736),(654,727)]) null)) (.cut 732 ⟨674406,710423,0,0⟩ (.tip false 6 [(162,145),(654,150)]) (.tip false 6 [(552,145),(654,93)]) null null) null) (.cut 741 ⟨735475,0,0,683869⟩ (.cut 672 ⟨0,0,735515,704320⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip false 6 [(552,94),(126,9)]) (.cut 94 ⟨724901,0,0,702011⟩ (.tip false 6 [(552,166),(264,719),(390,9)]) null null (.tip false 6 [(654,719),(552,94)]))) (.cut 32 ⟨0,0,730500,714919⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.cut 4 ⟨0,0,728000,716957⟩ null null (.tip false 6 [(654,719),(552,94)]) (.tip false 6 [(654,719),(552,94)])) null null (.tip false 6 [(654,719),(552,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724937,0,0,701975⟩ (.tip false 6 [(552,736)]) null null (.tip false 6 [(552,94)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip false 6 [(654,16),(552,94)]) (.cut 94 ⟨724937,0,0,701975⟩ (.tip false 6 [(654,719),(552,94)]) null null (.tip false 6 [(654,719),(552,94)])) null) null))) (.cut 21 ⟨0,680058,748500,0⟩ null (.tip false 6 [(654,756),(552,94)]) (.cut 19 ⟨0,688280,742500,0⟩ null (.cut 94 ⟨729693,0,0,697219⟩ (.tip false 6 [(654,20),(552,94)]) null null (.tip false 6 [(654,20),(552,94)])) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip false 6 [(552,94)]) (.tip false 6 [(654,719),(552,94)]) null) null) null)) null null (.cut 38 ⟨753928,0,730859,0⟩ (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 749 ⟨747613,0,743222,0⟩ (.tip false 6 [(654,756),(552,94),(126,794)]) null (.tip true 6 [(108,94)]) null) (.cut 749 ⟨747613,0,743222,0⟩ (.cut 20 ⟨0,684288,745500,0⟩ null (.tip true 6 [(108,94)]) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip true 6 [(132,19),(108,94)]) (.tip true 6 [(132,719),(108,94)]) null) null) null (.cut 18 ⟨0,691581,736500,0⟩ null (.tip true 6 [(132,19),(108,94)]) (.tip true 6 [(132,719),(108,94)]) null) null) null) null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 11 ⟨766000,0,0,674494⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip false 6 [(654,719)]) (.tip true 6 [(132,0),(108,94)]) null null) null null (.cut 72 ⟨769319,0,727518,0⟩ (.tip true 6 [(84,719),(108,72)]) null (.tip true 6 [(84,719),(108,686)]) null)) null (.cut 14 ⟨785000,0,0,670043⟩ (.cut 12 ⟨773000,0,0,671898⟩ (.tip true 6 [(108,94)]) null null (.tip true 6 [(108,6)])) null null (.cut 524 ⟨791004,693148,0,0⟩ (.tip true 6 [(108,6)]) (.tip true 6 [(108,677)]) null null)) null) null)) null null) null) (.cut 732 ⟨672223,712606,0,0⟩ (.tip true 6 [(60,84),(132,752)]) (.tip true 6 [(18,84),(108,94)]) null null) null))

private theorem check0 : TwoProductTree.inspect HighTotal.rows
    ⟨113,109,136,92⟩ ⟨18,22,32,21⟩ 323664252 66808070 ⟨800899,820199,833899,844599⟩ cert0 = true := by
  decide +kernel

include hij hj hbad hr in
theorem price0 : Quad.dot ⟨113,109,136,92⟩ (levels n) < 323664252 ∨
    Quad.dot ⟨18,22,32,21⟩ (levels n) < 66808070 :=
  TwoProductTree.sound (table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 check0

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
