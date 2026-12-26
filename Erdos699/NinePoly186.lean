module

public import Erdos699.NineCompact
public import Erdos699.NinePoly186Data
import Erdos699.NinePoly186J0
import Erdos699.NinePoly186J1
import Erdos699.NinePoly186J2
import Erdos699.NinePoly186J3
import Erdos699.NinePoly186J4
import Erdos699.NinePoly186J5
import Erdos699.NinePoly186J6
import Erdos699.NinePoly186J7

/-!
# Positive column-nine certificate from separate packed point checks
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P186

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

open Finset Slots Interpolation

set_option exponentiation.threshold 1000000

private theorem row0 : row data 8321 m axis 0 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 9 := ht
  interval_cases t
  · exact Compact.of_pack (r := 32) (by decide) packed00
  · exact Compact.of_pack (r := 27) (by decide) packed01
  · exact Compact.of_pack (r := 19) (by decide) packed02
  · exact Compact.of_pack (r := 14) (by decide) packed03
  · exact Compact.of_pack (r := 40) (by decide) packed04
  · exact Compact.of_pack (r := 32) (by decide) packed05
  · exact Compact.of_pack (r := 15) (by decide) packed06
  · exact Compact.of_pack (r := 2) (by decide) packed07
  · exact Compact.of_zero (by decide)

private theorem row1 : row data 8321 m axis 1 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 8 := ht
  interval_cases t
  · exact Compact.of_pack (r := 27) (by decide) packed10
  · exact Compact.of_pack (r := 18) (by decide) packed11
  · exact Compact.of_pack (r := 13) (by decide) packed12
  · exact Compact.of_pack (r := 35) (by decide) packed13
  · exact Compact.of_pack (r := 32) (by decide) packed14
  · exact Compact.of_pack (r := 31) (by decide) packed15
  · exact Compact.of_pack (r := 18) (by decide) packed16
  · exact Compact.of_pack (r := 6) (by decide) packed17

private theorem row2 : row data 8321 m axis 2 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 7 := ht
  interval_cases t
  · exact Compact.of_pack (r := 19) (by decide) packed20
  · exact Compact.of_pack (r := 13) (by decide) packed21
  · exact Compact.of_pack (r := 35) (by decide) packed22
  · exact Compact.of_pack (r := 28) (by decide) packed23
  · exact Compact.of_pack (r := 32) (by decide) packed24
  · exact Compact.of_pack (r := 35) (by decide) packed25
  · exact Compact.of_pack (r := 23) (by decide) packed26

private theorem row3 : row data 8321 m axis 3 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 6 := ht
  interval_cases t
  · exact Compact.of_pack (r := 14) (by decide) packed30
  · exact Compact.of_pack (r := 35) (by decide) packed31
  · exact Compact.of_pack (r := 28) (by decide) packed32
  · exact Compact.of_pack (r := 28) (by decide) packed33
  · exact Compact.of_pack (r := 36) (by decide) packed34
  · exact Compact.of_pack (r := 40) (by decide) packed35

private theorem row4 : row data 8321 m axis 4 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 5 := ht
  interval_cases t
  · exact Compact.of_pack (r := 40) (by decide) packed40
  · exact Compact.of_pack (r := 32) (by decide) packed41
  · exact Compact.of_pack (r := 32) (by decide) packed42
  · exact Compact.of_pack (r := 36) (by decide) packed43
  · exact Compact.of_pack (r := 45) (by decide) packed44

private theorem row5 : row data 8321 m axis 5 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 4 := ht
  interval_cases t
  · exact Compact.of_pack (r := 32) (by decide) packed50
  · exact Compact.of_pack (r := 31) (by decide) packed51
  · exact Compact.of_pack (r := 35) (by decide) packed52
  · exact Compact.of_pack (r := 40) (by decide) packed53

private theorem row6 : row data 8321 m axis 6 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 3 := ht
  interval_cases t
  · exact Compact.of_pack (r := 15) (by decide) packed60
  · exact Compact.of_pack (r := 18) (by decide) packed61
  · exact Compact.of_pack (r := 23) (by decide) packed62

private theorem row7 : row data 8321 m axis 7 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 2 := ht
  interval_cases t
  · exact Compact.of_pack (r := 2) (by decide) packed70
  · exact Compact.of_pack (r := 6) (by decide) packed71

private theorem row8 : row data 8321 m axis 8 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 1 := ht
  interval_cases t
  · exact Compact.of_zero (by decide)

private theorem all_rows (s : ℕ) (hs : s < 9) : row data 8321 m axis s = true := by
  interval_cases s
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

theorem bound {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    n^503 ≤ 2^20673 * ∏ p ∈ indices 9, top n 9 p ^ m (pos p) :=
  certificate (L:=data) (D:=186) (B:=7612) (M:=1219) (A:=265) (h:=8321) (axis:=axis)
    hij hj ht hd hbad (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) all_rows

end Erdos699.Peaks.Nine.P186
