module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00_32 : test 30000000 33333300 3 2 = true := by decide +kernel
private theorem s00_52 : test 30000000 33333300 5 2 = true := by decide +kernel
private theorem s00_72 : test 30000000 33333300 7 2 = true := by decide +kernel
private theorem s00_53 : test 30000000 33333300 5 3 = true := by decide +kernel
private theorem s00_73 : test 30000000 33333300 7 3 = true := by decide +kernel
private theorem s00_75 : test 30000000 33333300 7 5 = true := by decide +kernel
private theorem s01_32 : test 33333300 37036968 3 2 = true := by decide +kernel
private theorem s01_52 : test 33333300 37036968 5 2 = true := by decide +kernel
private theorem s01_72 : test 33333300 37036968 7 2 = true := by decide +kernel
private theorem s01_53 : test 33333300 37036968 5 3 = true := by decide +kernel
private theorem s01_73 : test 33333300 37036968 7 3 = true := by decide +kernel
private theorem s01_75 : test 33333300 37036968 7 5 = true := by decide +kernel
private theorem s02_32 : test 37036968 40000000 3 2 = true := by decide +kernel
private theorem s02_52 : test 37036968 40000000 5 2 = true := by decide +kernel
private theorem s02_72 : test 37036968 40000000 7 2 = true := by decide +kernel
private theorem s02_53 : test 37036968 40000000 5 3 = true := by decide +kernel
private theorem s02_73 : test 37036968 40000000 7 3 = true := by decide +kernel
private theorem s02_75 : test 37036968 40000000 7 5 = true := by decide +kernel

theorem chain6 : Chain 30000000 40000000 :=
  (.join (pairs s00_32 s00_52 s00_72 s00_53 s00_73 s00_75)
    (.join (pairs s01_32 s01_52 s01_72 s01_53 s01_73 s01_75)
    (pairs s02_32 s02_52 s02_72 s02_53 s02_73 s02_75)))

end Erdos699.Peaks.NineLarge
