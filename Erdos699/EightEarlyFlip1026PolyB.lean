module

public import Erdos699.EightSignedCheck3150
public import Erdos699.EightEarlyFlip1026PolyBData
import Erdos699.EightEarlyFlip1026PolyBJ0
import Erdos699.EightEarlyFlip1026PolyBJ1
import Erdos699.EightEarlyFlip1026PolyBJ2
import Erdos699.EightEarlyFlip1026PolyBJ3
import Erdos699.EightEarlyFlip1026PolyBJ4
import Erdos699.EightEarlyFlip1026PolyBJ5
import Erdos699.EightEarlyFlip1026PolyBJ6
import Erdos699.EightEarlyFlip1026PolyBJ7

/-!
# Equality of all required low-order Taylor coefficients for signed tables
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip1026.Poly

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem rowB0 : Signed.testRow P Q 10134 m axis 0 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 8 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 49) (by decide) joinedB00
  · exact Signed.Compact.of_pack (r := 13) (by decide) joinedB01
  · exact Signed.Compact.of_pack (r := 15) (by decide) joinedB02
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedB03
  · exact Signed.Compact.of_pack (r := 31) (by decide) joinedB04
  · exact Signed.Compact.of_pack (r := 14) (by decide) joinedB05
  · exact Signed.Compact.of_zero (by decide)
  · exact Signed.Compact.of_zero (by decide)
private theorem rowB1 : Signed.testRow P Q 10134 m axis 1 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 7 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 13) (by decide) joinedB10
  · exact Signed.Compact.of_pack (r := 22) (by decide) joinedB11
  · exact Signed.Compact.of_pack (r := 43) (by decide) joinedB12
  · exact Signed.Compact.of_pack (r := 33) (by decide) joinedB13
  · exact Signed.Compact.of_pack (r := 36) (by decide) joinedB14
  · exact Signed.Compact.of_pack (r := 2) (by decide) joinedB15
  · exact Signed.Compact.of_pack (r := 11) (by decide) joinedB16
private theorem rowB2 : Signed.testRow P Q 10134 m axis 2 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 6 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 15) (by decide) joinedB20
  · exact Signed.Compact.of_pack (r := 43) (by decide) joinedB21
  · exact Signed.Compact.of_pack (r := 30) (by decide) joinedB22
  · exact Signed.Compact.of_pack (r := 31) (by decide) joinedB23
  · exact Signed.Compact.of_pack (r := 17) (by decide) joinedB24
  · exact Signed.Compact.of_pack (r := 26) (by decide) joinedB25
private theorem rowB3 : Signed.testRow P Q 10134 m axis 3 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 5 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 39) (by decide) joinedB30
  · exact Signed.Compact.of_pack (r := 33) (by decide) joinedB31
  · exact Signed.Compact.of_pack (r := 31) (by decide) joinedB32
  · exact Signed.Compact.of_pack (r := 15) (by decide) joinedB33
  · exact Signed.Compact.of_pack (r := 44) (by decide) joinedB34
private theorem rowB4 : Signed.testRow P Q 10134 m axis 4 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 4 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 31) (by decide) joinedB40
  · exact Signed.Compact.of_pack (r := 36) (by decide) joinedB41
  · exact Signed.Compact.of_pack (r := 17) (by decide) joinedB42
  · exact Signed.Compact.of_pack (r := 44) (by decide) joinedB43
private theorem rowB5 : Signed.testRow P Q 10134 m axis 5 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 3 := ht
  interval_cases t
  · exact Signed.Compact.of_pack (r := 14) (by decide) joinedB50
  · exact Signed.Compact.of_pack (r := 2) (by decide) joinedB51
  · exact Signed.Compact.of_pack (r := 26) (by decide) joinedB52
private theorem rowB6 : Signed.testRow P Q 10134 m axis 6 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 2 := ht
  interval_cases t
  · exact Signed.Compact.of_zero (by decide)
  · exact Signed.Compact.of_pack (r := 11) (by decide) joinedB61
private theorem rowB7 : Signed.testRow P Q 10134 m axis 7 = true := by
  apply Signed.Compact.row_of_points
  intro t ht
  have hlt : t < 1 := ht
  interval_cases t
  · exact Signed.Compact.of_zero (by decide)
theorem goodB : Signed.Good P Q 164 9509 m axis := by
  apply Signed.check (h:=10134) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  intro s hs
  interval_cases s
  · exact rowB0
  · exact rowB1
  · exact rowB2
  · exact rowB3
  · exact rowB4
  · exact rowB5
  · exact rowB6
  · exact rowB7

end Erdos699.Peaks.Eight.Flip1026.Poly
