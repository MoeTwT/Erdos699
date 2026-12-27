module

public import Erdos699.EightEarlyFlatThreePoly87BR0

/-!
# Checking signed Taylor conditions at first coordinate 2 through 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatThree.P87

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowB2 : Signed.testRow P Q 1917 m axis 2 = true := by
  decide +kernel

theorem rowB3 : Signed.testRow P Q 1917 m axis 3 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.FlatThree.P87
