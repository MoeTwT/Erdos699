module

public import Erdos699.EightEarlyFlatThreePoly87AR0

/-!
# Checking signed Taylor conditions at first coordinate 4 through 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatThree.P87

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

theorem rowA4 : Signed.testRow L R 1917 m axis 4 = true := by
  decide +kernel

theorem rowA5 : Signed.testRow L R 1917 m axis 5 = true := by
  decide +kernel

theorem rowA6 : Signed.testRow L R 1917 m axis 6 = true := by
  decide +kernel

theorem rowA7 : Signed.testRow L R 1917 m axis 7 = true := by
  decide +kernel

end Erdos699.Peaks.Eight.FlatThree.P87
