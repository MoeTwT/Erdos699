module

public import Erdos699.EightUniqueRows26
public import Erdos699.EightRimTotals5102

/-! # The row 2 and row 6 implication across all totals -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def lastRows (k : ℕ) : List Rows :=
  (rimRows k).filter fun q => decide (q.r2 ≤ 2 → 5 ≤ q.r6)

theorem counts_in_last {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    counts n j ∈ lastRows (strongCount n j) := by
  have h := Projected.Gaps.two_six hij hj hbad hr
  simp only [← rowPoints_card] at h
  exact List.mem_filter.mpr ⟨counts_in_rim hij hj hbad hr,decide_eq_true h⟩

theorem last_sizes :
    [26,27,28,29,30,31,32,33,34,35,36].map (fun k => (lastRows k).length) =
      [1,6,13,20,25,27,23,16,9,4,1] := by decide +kernel

theorem last_rows_27 : lastRows 27 =
    [⟨1,2,2,4,5,2,5,6⟩, ⟨1,2,2,4,5,2,6,5⟩, ⟨1,2,2,4,5,3,5,5⟩,
     ⟨1,2,3,4,5,2,4,6⟩, ⟨1,2,3,4,5,2,5,5⟩, ⟨1,2,3,4,5,2,6,4⟩] := by decide +kernel

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
