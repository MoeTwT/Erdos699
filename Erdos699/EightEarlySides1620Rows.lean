module

public import Erdos699.EightEarlyInterleave

/-!
# Three-prime estimates for the interpolation certificate
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620
open Slots Nine Fourteen Grid

def rows := Interleave.table .ordinary []

theorem rows_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n) := by
  apply Interleave.table_valid hn hn14
  intro r h
  cases h

end Erdos699.Peaks.Eight.Sides1620
