module

public import Erdos699.EightEarlySteps

/-! Twelve ordered pairs on each logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.EightLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 2000000 2333296 = true := by decide +kernel
private theorem s01 : ok 2333296 2722142 = true := by decide +kernel
private theorem s02 : ok 2722142 3175795 = true := by decide +kernel
private theorem s03 : ok 3175795 3705057 = true := by decide +kernel
private theorem s04 : ok 3705057 4322530 = true := by decide +kernel
private theorem s05 : ok 4322530 5042915 = true := by decide +kernel
private theorem s06 : ok 5042915 5883364 = true := by decide +kernel
private theorem s07 : ok 5883364 6000000 = true := by decide +kernel

theorem chain3 : Chain 2000000 6000000 :=
  (.join (.join (.join (.step s00)
    (.step s01))
    (.join (.step s02)
    (.step s03)))
    (.join (.join (.step s04)
    (.step s05))
    (.join (.step s06)
    (.step s07))))

end Erdos699.Peaks.EightLarge
