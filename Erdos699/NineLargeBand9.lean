module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00_32 : test 49382648 54869576 3 2 = true := by decide +kernel
private theorem s00_52 : test 49382648 54869576 5 2 = true := by decide +kernel
private theorem s00_72 : test 49382648 54869576 7 2 = true := by decide +kernel
private theorem s00_53 : test 49382648 54869576 5 3 = true := by decide +kernel
private theorem s00_73 : test 49382648 54869576 7 3 = true := by decide +kernel
private theorem s00_75 : test 49382648 54869576 7 5 = true := by decide +kernel

theorem chain9 : Chain 49382648 54869576 :=
  (pairs s00_32 s00_52 s00_72 s00_53 s00_73 s00_75)

end Erdos699.Peaks.NineLarge
