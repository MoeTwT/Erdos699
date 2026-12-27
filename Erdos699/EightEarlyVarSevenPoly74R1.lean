module

public import Erdos699.EightEarlyVarSevenPoly74R0

/-!
# Checking Taylor conditions at first coordinate 3 through 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.VarSeven.P74
open Nine.Interpolation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1000000

theorem row3 : row data 1353 m axis 3 = true := by decide +kernel
theorem row4 : row data 1353 m axis 4 = true := by decide +kernel
theorem row5 : row data 1353 m axis 5 = true := by decide +kernel
theorem row6 : row data 1353 m axis 6 = true := by decide +kernel
theorem row7 : row data 1353 m axis 7 = true := by decide +kernel

end Erdos699.Peaks.Eight.VarSeven.P74
