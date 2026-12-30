module

public import Erdos699.EightBalance26
public import Erdos699.EightJetNearRows

/-! # Row counts for twenty-six strong marks after filling one short row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def shortRows26 : List Rows :=
  remaining26.filter fun q => decide (q.r1 = 2 ∨ q.r2 = 3)

theorem short_rows_size : shortRows26.length = 46 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

theorem short_rows_at_26 : counts n j ∈ shortRows26 := by
  have h := Projected.NearRows.card_first_or_second hij hj hbad hr
  simp only [← rowPoints_card] at h
  exact List.mem_filter.mpr ⟨remaining_at_26 hij hj hbad hr ht,decide_eq_true h⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
