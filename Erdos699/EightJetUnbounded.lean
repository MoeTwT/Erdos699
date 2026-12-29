module

public import Erdos699.EightJetToCore

/-!
# A degree inequality with four unbounded row orders

For the occupied rows 0, 1, 2 and 5 assume the orders 65, 51, 41 and 22.
The other four orders are arbitrary natural numbers. Any violation of the
claimed degree bound can be moved to the single degree-177 test, by adding
an underfilled row or removing an overloaded row. Each move decreases the
distance to the target by one while preserving the degree defect.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Finset RowMove

set_option Elab.async false
set_option maxHeartbeats 46000

variable {K : Type} [Field K] [CharZero K]

/-- The free-row contribution is additive, with no degree cutoff. -/
theorem free_degree {r : Fin 8 → ℕ} (occ : ∀ i ∉ free, r i = core i)
    {F : Plane K} (hf : F ≠ 0) (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    load r + 52 ≤ F.totalDegree := by
  apply Nat.le_of_not_lt
  intro hd
  exact force_core (K:=K) r occ ⟨F,hf,Nat.le_of_lt_succ hd,hm⟩

end Erdos699.JetCover.Grid.Seven
