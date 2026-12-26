module

public import Erdos699.EightEarlySteps

/-! Twelve ordered pairs on each logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.EightLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00_23 : test 6000000 6999964 2 3 = true := by decide +kernel
private theorem s00_25 : test 6000000 6999964 2 5 = true := by decide +kernel
private theorem s00_27 : test 6000000 6999964 2 7 = true := by decide +kernel
private theorem s00_32 : test 6000000 6999964 3 2 = true := by decide +kernel
private theorem s00_35 : test 6000000 6999964 3 5 = true := by decide +kernel
private theorem s00_37 : test 6000000 6999964 3 7 = true := by decide +kernel
private theorem s00_52 : test 6000000 6999964 5 2 = true := by decide +kernel
private theorem s00_53 : test 6000000 6999964 5 3 = true := by decide +kernel
private theorem s00_57 : test 6000000 6999964 5 7 = true := by decide +kernel
private theorem s00_72 : test 6000000 6999964 7 2 = true := by decide +kernel
private theorem s00_73 : test 6000000 6999964 7 3 = true := by decide +kernel
private theorem s00_75 : test 6000000 6999964 7 5 = true := by decide +kernel
private theorem s01_23 : test 6999964 8166587 2 3 = true := by decide +kernel
private theorem s01_25 : test 6999964 8166587 2 5 = true := by decide +kernel
private theorem s01_27 : test 6999964 8166587 2 7 = true := by decide +kernel
private theorem s01_32 : test 6999964 8166587 3 2 = true := by decide +kernel
private theorem s01_35 : test 6999964 8166587 3 5 = true := by decide +kernel
private theorem s01_37 : test 6999964 8166587 3 7 = true := by decide +kernel
private theorem s01_52 : test 6999964 8166587 5 2 = true := by decide +kernel
private theorem s01_53 : test 6999964 8166587 5 3 = true := by decide +kernel
private theorem s01_57 : test 6999964 8166587 5 7 = true := by decide +kernel
private theorem s01_72 : test 6999964 8166587 7 2 = true := by decide +kernel
private theorem s01_73 : test 6999964 8166587 7 3 = true := by decide +kernel
private theorem s01_75 : test 6999964 8166587 7 5 = true := by decide +kernel
private theorem s02_23 : test 8166587 9527648 2 3 = true := by decide +kernel
private theorem s02_25 : test 8166587 9527648 2 5 = true := by decide +kernel
private theorem s02_27 : test 8166587 9527648 2 7 = true := by decide +kernel
private theorem s02_32 : test 8166587 9527648 3 2 = true := by decide +kernel
private theorem s02_35 : test 8166587 9527648 3 5 = true := by decide +kernel
private theorem s02_37 : test 8166587 9527648 3 7 = true := by decide +kernel
private theorem s02_52 : test 8166587 9527648 5 2 = true := by decide +kernel
private theorem s02_53 : test 8166587 9527648 5 3 = true := by decide +kernel
private theorem s02_57 : test 8166587 9527648 5 7 = true := by decide +kernel
private theorem s02_72 : test 8166587 9527648 7 2 = true := by decide +kernel
private theorem s02_73 : test 8166587 9527648 7 3 = true := by decide +kernel
private theorem s02_75 : test 8166587 9527648 7 5 = true := by decide +kernel
private theorem s03_23 : test 9527648 10000000 2 3 = true := by decide +kernel
private theorem s03_25 : test 9527648 10000000 2 5 = true := by decide +kernel
private theorem s03_27 : test 9527648 10000000 2 7 = true := by decide +kernel
private theorem s03_32 : test 9527648 10000000 3 2 = true := by decide +kernel
private theorem s03_35 : test 9527648 10000000 3 5 = true := by decide +kernel
private theorem s03_37 : test 9527648 10000000 3 7 = true := by decide +kernel
private theorem s03_52 : test 9527648 10000000 5 2 = true := by decide +kernel
private theorem s03_53 : test 9527648 10000000 5 3 = true := by decide +kernel
private theorem s03_57 : test 9527648 10000000 5 7 = true := by decide +kernel
private theorem s03_72 : test 9527648 10000000 7 2 = true := by decide +kernel
private theorem s03_73 : test 9527648 10000000 7 3 = true := by decide +kernel
private theorem s03_75 : test 9527648 10000000 7 5 = true := by decide +kernel

theorem chain4 : Chain 6000000 10000000 :=
  (.join (.join (pairs s00_23 s00_25 s00_27 s00_32 s00_35 s00_37 s00_52 s00_53 s00_57 s00_72 s00_73 s00_75)
    (pairs s01_23 s01_25 s01_27 s01_32 s01_35 s01_37 s01_52 s01_53 s01_57 s01_72 s01_73 s01_75))
    (.join (pairs s02_23 s02_25 s02_27 s02_32 s02_35 s02_37 s02_52 s02_53 s02_57 s02_72 s02_73 s02_75)
    (pairs s03_23 s03_25 s03_27 s03_32 s03_35 s03_37 s03_52 s03_53 s03_57 s03_72 s03_73 s03_75)))

end Erdos699.Peaks.EightLarge
