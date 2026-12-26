module

public import Erdos699.EightInterpolation
public import Erdos699.NineCompact
public import Erdos699.EightEarlyPoly36Case122Data
import Erdos699.EightEarlyPoly36Case122J0
import Erdos699.EightEarlyPoly36Case122J1
import Erdos699.EightEarlyPoly36Case122J2
import Erdos699.EightEarlyPoly36Case122J3
import Erdos699.EightEarlyPoly36Case122J4
import Erdos699.EightEarlyPoly36Case122J5
import Erdos699.EightEarlyPoly36Case122J6
import Erdos699.EightEarlyPoly36Case122J7

/-!
# Certificate for column eight from separately checked Taylor conditions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P36Case122
open Nine.Interpolation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem row0 : row data 2154 m axis 0 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 9 := ht
  interval_cases t
  · exact Compact.of_pack (r := 2) (by decide) packed00
  · exact Compact.of_pack (r := 7) (by decide) packed01
  · exact Compact.of_pack (r := 40) (by decide) packed02
  · exact Compact.of_pack (r := 19) (by decide) packed03
  · exact Compact.of_pack (r := 25) (by decide) packed04
  · exact Compact.of_pack (r := 16) (by decide) packed05
  · exact Compact.of_pack (r := 1) (by decide) packed06
  · exact Compact.of_pack (r := 4) (by decide) packed07
  · exact Compact.of_zero (by decide)

private theorem row1 : row data 2154 m axis 1 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 8 := ht
  interval_cases t
  · exact Compact.of_pack (r := 7) (by decide) packed10
  · exact Compact.of_pack (r := 39) (by decide) packed11
  · exact Compact.of_pack (r := 9) (by decide) packed12
  · exact Compact.of_pack (r := 27) (by decide) packed13
  · exact Compact.of_pack (r := 21) (by decide) packed14
  · exact Compact.of_pack (r := 6) (by decide) packed15
  · exact Compact.of_pack (r := 9) (by decide) packed16
  · exact Compact.of_zero (by decide)

private theorem row2 : row data 2154 m axis 2 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 7 := ht
  interval_cases t
  · exact Compact.of_pack (r := 40) (by decide) packed20
  · exact Compact.of_pack (r := 9) (by decide) packed21
  · exact Compact.of_pack (r := 18) (by decide) packed22
  · exact Compact.of_pack (r := 24) (by decide) packed23
  · exact Compact.of_pack (r := 12) (by decide) packed24
  · exact Compact.of_pack (r := 15) (by decide) packed25
  · exact Compact.of_zero (by decide)

private theorem row3 : row data 2154 m axis 3 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 6 := ht
  interval_cases t
  · exact Compact.of_pack (r := 19) (by decide) packed30
  · exact Compact.of_pack (r := 27) (by decide) packed31
  · exact Compact.of_pack (r := 24) (by decide) packed32
  · exact Compact.of_pack (r := 24) (by decide) packed33
  · exact Compact.of_pack (r := 30) (by decide) packed34
  · exact Compact.of_zero (by decide)

private theorem row4 : row data 2154 m axis 4 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 5 := ht
  interval_cases t
  · exact Compact.of_pack (r := 25) (by decide) packed40
  · exact Compact.of_pack (r := 21) (by decide) packed41
  · exact Compact.of_pack (r := 12) (by decide) packed42
  · exact Compact.of_pack (r := 30) (by decide) packed43
  · exact Compact.of_zero (by decide)

private theorem row5 : row data 2154 m axis 5 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 4 := ht
  interval_cases t
  · exact Compact.of_pack (r := 16) (by decide) packed50
  · exact Compact.of_pack (r := 6) (by decide) packed51
  · exact Compact.of_pack (r := 15) (by decide) packed52
  · exact Compact.of_zero (by decide)

private theorem row6 : row data 2154 m axis 6 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 3 := ht
  interval_cases t
  · exact Compact.of_pack (r := 1) (by decide) packed60
  · exact Compact.of_pack (r := 9) (by decide) packed61
  · exact Compact.of_zero (by decide)

private theorem row7 : row data 2154 m axis 7 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 2 := ht
  interval_cases t
  · exact Compact.of_pack (r := 4) (by decide) packed70
  · exact Compact.of_zero (by decide)

private theorem all_rows (s : ℕ) (hs : s < 8) : row data 2154 m axis s = true := by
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
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^1689 * n^270 ∧ Covers j (n-j) F m :=
  Eight.Interpolation.witness (L:=data) (D:=122) (B:=1689) (A:=74)
    (h:=2154) (axis:=axis) (m:=m) hij hj (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) all_rows

end Erdos699.Peaks.Eight.P36Case122
