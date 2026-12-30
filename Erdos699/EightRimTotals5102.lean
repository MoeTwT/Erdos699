module

public import Erdos699.EightAllTotals5102
public import Erdos699.EightJetSecondSeventh
public import Erdos699.EightJetRimDirect

/-! # Row counts under the two last-row tests -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def rimRows (k : ℕ) : List Rows :=
  (shapeRows k).filter fun q => decide
    ((q.r2 ≤ 2 → 5 ≤ q.r7) ∧ 10 ≤ q.r6 + q.r7)

theorem ten_on_last_two {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    10 ≤ (strongMarks n j 6).card + (strongMarks n j 7).card := by
  have h6 := four_each hij hj hbad hr (by decide : 6 ∈ frees)
  have h7 := four_each hij hj hbad hr (by decide : 7 ∈ frees)
  simp only [rowPoints_card] at h6 h7
  have ha := Projected.Gaps.six_seven hij hj hbad hr
  have hb := Projected.Gaps.rimDirectSeven hij hj hbad hr
  by_cases hs : (strongMarks n j 6).card ≤ 4
  · have := ha hs
    omega
  by_cases ht : (strongMarks n j 6).card ≤ 5
  · have := hb ht
    omega
  omega

theorem counts_in_rim {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    counts n j ∈ rimRows (strongCount n j) := by
  have h2 := Projected.Gaps.second_seventh hij hj hbad hr
  have h5 := ten_on_last_two hij hj hbad hr
  simp only [← rowPoints_card] at h2 h5
  exact List.mem_filter.mpr ⟨counts_in_shape hij hj hbad hr,decide_eq_true ⟨h2,h5⟩⟩

theorem rim_sizes :
    [26,27,28,29,30,31,32,33,34,35,36].map (fun k => (rimRows k).length) =
      [2,8,16,23,28,29,24,16,9,4,1] := by decide +kernel

theorem rim_rows_27 : rimRows 27 =
    [⟨1,2,2,4,5,2,4,7⟩, ⟨1,2,2,4,5,2,5,6⟩, ⟨1,2,2,4,5,2,6,5⟩,
     ⟨1,2,2,4,5,3,4,6⟩, ⟨1,2,2,4,5,3,5,5⟩, ⟨1,2,3,4,5,2,4,6⟩,
     ⟨1,2,3,4,5,2,5,5⟩, ⟨1,2,3,4,5,2,6,4⟩] := by decide +kernel

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
