module

public import Erdos699.EightFiveRows26
public import Erdos699.EightJetRimSeven

/-! # Two row vectors at twenty-six marks in 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def twoRows26 : List Rows :=
  fiveRows26.filter fun q => decide
    ((q.r2 ≤ 2 → q.r6 ≤ 6 → 5 ≤ q.r7) ∧ (q.r5 ≤ 2 → q.r6 ≤ 5 → 5 ≤ q.r7))

theorem two_rows_list : twoRows26 =
    [⟨1,2,2,4,5,2,4,6⟩, ⟨1,2,2,4,5,2,5,5⟩] := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem two_rows_at_26 : counts n j ∈ twoRows26 := by
  have ha := Projected.Gaps.rimTwoSeven hij hj hbad hr
  have hb := Projected.Gaps.rimFiveSeven hij hj hbad hr
  simp only [← rowPoints_card] at ha hb
  exact List.mem_filter.mpr ⟨five_rows_at_26 hij hj hbad hr ht,decide_eq_true ⟨ha,hb⟩⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
