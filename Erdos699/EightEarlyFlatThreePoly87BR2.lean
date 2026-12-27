module

public import Erdos699.EightEarlyFlatThreePoly87BR0

/-!
# Checking signed Taylor conditions at first coordinate 4 through 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatThree.P87

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowB4 : Signed.testRow P Q 1917 m axis 4 = true := by
  decide +kernel

theorem rowB5 : Signed.testRow P Q 1917 m axis 5 = true := by
  decide +kernel

theorem rowB6 : Signed.testRow P Q 1917 m axis 6 = true := by
  decide +kernel

theorem rowB7 : Signed.testRow P Q 1917 m axis 7 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.FlatThree.P87
