module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00_32 : test 92921902 100000000 3 2 = true := by decide +kernel
private theorem s00_52 : test 92921902 100000000 5 2 = true := by decide +kernel
private theorem s00_72 : test 92921902 100000000 7 2 = true := by decide +kernel
private theorem s00_53 : test 92921902 100000000 5 3 = true := by decide +kernel
private theorem s00_73 : test 92921902 100000000 7 3 = true := by decide +kernel
private theorem s00_75 : test 92921902 100000000 7 5 = true := by decide +kernel

theorem chain15 : Chain 92921902 100000000 :=
  (pairs s00_32 s00_52 s00_72 s00_53 s00_73 s00_75)

end Erdos699.Peaks.NineLarge
