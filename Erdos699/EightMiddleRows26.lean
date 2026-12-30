module

public import Erdos699.EightShortRows26
public import Erdos699.EightJetStrongTwo
public import Erdos699.EightJetStrongFive

/-! # At least two strong marks on rows two and five -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def middleRows26 : List Rows :=
  shortRows26.filter fun q => decide (2 ≤ q.r2 ∧ 2 ≤ q.r5)

theorem middle_rows_size : middleRows26.length = 15 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem middle_rows_at_26 : counts n j ∈ middleRows26 := by
  have h2 := Projected.SingleRow.two_two hij hj hbad hr
  have h5 := Projected.SingleRow.five_two hij hj hbad hr
  simp only [← rowPoints_card] at h2 h5
  exact List.mem_filter.mpr ⟨short_rows_at_26 hij hj hbad hr ht,decide_eq_true ⟨h2,h5⟩⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
