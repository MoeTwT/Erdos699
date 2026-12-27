module

public import Erdos699.EightEarlyVarThreePoly61R0
public import Erdos699.EightEarlyVarThreePoly61R1

/-!
# Positive polynomial of degree 61 checked across all rows
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.VarThree.P61
open Nine.Interpolation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1000000

private theorem all_rows (s : ℕ) (hs : s < 8) : row data 604 m axis s = true := by
  interval_cases s
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^371 * n^251 ∧ Covers j (n-j) F m :=
  Eight.Interpolation.witness (L:=data) (D:=61) (B:=371) (A:=95)
    (h:=604) (axis:=axis) (m:=m) hij hj (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) all_rows

end Erdos699.Peaks.Eight.VarThree.P61
