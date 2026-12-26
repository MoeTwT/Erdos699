module

public import Erdos699.EightEarlySteps

/-! Twelve ordered pairs on each logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.EightLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00_23 : test 87202663 100000000 2 3 = true := by decide +kernel
private theorem s00_25 : test 87202663 100000000 2 5 = true := by decide +kernel
private theorem s00_27 : test 87202663 100000000 2 7 = true := by decide +kernel
private theorem s00_32 : test 87202663 100000000 3 2 = true := by decide +kernel
private theorem s00_35 : test 87202663 100000000 3 5 = true := by decide +kernel
private theorem s00_37 : test 87202663 100000000 3 7 = true := by decide +kernel
private theorem s00_52 : test 87202663 100000000 5 2 = true := by decide +kernel
private theorem s00_53 : test 87202663 100000000 5 3 = true := by decide +kernel
private theorem s00_57 : test 87202663 100000000 5 7 = true := by decide +kernel
private theorem s00_72 : test 87202663 100000000 7 2 = true := by decide +kernel
private theorem s00_73 : test 87202663 100000000 7 3 = true := by decide +kernel
private theorem s00_75 : test 87202663 100000000 7 5 = true := by decide +kernel

theorem chain17 : Chain 87202663 100000000 :=
  (pairs s00_23 s00_25 s00_27 s00_32 s00_35 s00_37 s00_52 s00_53 s00_57 s00_72 s00_73 s00_75)

end Erdos699.Peaks.EightLarge
