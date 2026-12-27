module

public import Erdos699.EightSignedCheck3150
public import Erdos699.EightProduct2021PolyAData
import Erdos699.EightProduct2021PolyAJ0
import Erdos699.EightProduct2021PolyAJ1
import Erdos699.EightProduct2021PolyAJ2
import Erdos699.EightProduct2021PolyAJ3
import Erdos699.EightProduct2021PolyAJ4
import Erdos699.EightProduct2021PolyAJ5
import Erdos699.EightProduct2021PolyAJ6
import Erdos699.EightProduct2021PolyAJ7

/-!
# Equality of all required low-order Taylor coefficients for signed tables
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2021.Poly

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem rowA0 : Signed.testRow L R 3886 m axis 0 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 8 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 20) (by decide) joinedA00
  · exact Signed.Compact.of_pack (r := 5) (by decide) joinedA01
  · exact Signed.Compact.of_pack (r := 18) (by decide) joinedA02
  · exact Signed.Compact.of_pack (r := 43) (by decide) joinedA03
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA04
  · exact Signed.Compact.of_pack (r := 24) (by decide) joinedA05
  · exact Signed.Compact.of_pack (r := 13) (by decide) joinedA06
  · exact Signed.Compact.of_pack (r := 5) (by decide) joinedA07
private theorem rowA1 : Signed.testRow L R 3886 m axis 1 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 7 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 5) (by decide) joinedA10
  · exact Signed.Compact.of_pack (r := 18) (by decide) joinedA11
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA12
  · exact Signed.Compact.of_pack (r := 30) (by decide) joinedA13
  · exact Signed.Compact.of_pack (r := 34) (by decide) joinedA14
  · exact Signed.Compact.of_pack (r := 23) (by decide) joinedA15
  · exact Signed.Compact.of_pack (r := 15) (by decide) joinedA16
private theorem rowA2 : Signed.testRow L R 3886 m axis 2 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 6 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 18) (by decide) joinedA20
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA21
  · exact Signed.Compact.of_pack (r := 26) (by decide) joinedA22
  · exact Signed.Compact.of_pack (r := 25) (by decide) joinedA23
  · exact Signed.Compact.of_pack (r := 33) (by decide) joinedA24
  · exact Signed.Compact.of_pack (r := 25) (by decide) joinedA25
private theorem rowA3 : Signed.testRow L R 3886 m axis 3 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 5 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 43) (by decide) joinedA30
  · exact Signed.Compact.of_pack (r := 30) (by decide) joinedA31
  · exact Signed.Compact.of_pack (r := 25) (by decide) joinedA32
  · exact Signed.Compact.of_pack (r := 28) (by decide) joinedA33
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA34
private theorem rowA4 : Signed.testRow L R 3886 m axis 4 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 4 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA40
  · exact Signed.Compact.of_pack (r := 34) (by decide) joinedA41
  · exact Signed.Compact.of_pack (r := 33) (by decide) joinedA42
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedA43
private theorem rowA5 : Signed.testRow L R 3886 m axis 5 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 3 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 24) (by decide) joinedA50
  · exact Signed.Compact.of_pack (r := 23) (by decide) joinedA51
  · exact Signed.Compact.of_pack (r := 25) (by decide) joinedA52
private theorem rowA6 : Signed.testRow L R 3886 m axis 6 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 2 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 13) (by decide) joinedA60
  · exact Signed.Compact.of_pack (r := 15) (by decide) joinedA61
private theorem rowA7 : Signed.testRow L R 3886 m axis 7 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 1 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 5) (by decide) joinedA70
theorem goodA : Signed.Good L R 167 3250 m axis := by
  apply Signed.check (h:=3886) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  intro s hs
  interval_cases s
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3
  · exact rowA4
  · exact rowA5
  · exact rowA6
  · exact rowA7

end Erdos699.Peaks.Eight.Product2021.Poly
