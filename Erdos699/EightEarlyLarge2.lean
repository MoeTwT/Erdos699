module

public import Erdos699.EightEarlySteps

/-! Twelve ordered pairs on each logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.EightLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 524288 611632 = true := by decide +kernel
private theorem s01 : ok 611632 713534 = true := by decide +kernel
private theorem s02 : ok 713534 832419 = true := by decide +kernel
private theorem s03 : ok 832419 971119 = true := by decide +kernel
private theorem s04 : ok 971119 1132935 = true := by decide +kernel
private theorem s05 : ok 1132935 1321720 = true := by decide +kernel
private theorem s06 : ok 1321720 1541970 = true := by decide +kernel
private theorem s07 : ok 1541970 1798928 = true := by decide +kernel
private theorem s08 : ok 1798928 2000000 = true := by decide +kernel

theorem chain2 : Chain 524288 2000000 :=
  (.join (.join (.join (.step s00)
    (.step s01))
    (.join (.step s02)
    (.step s03)))
    (.join (.join (.step s04)
    (.step s05))
    (.join (.step s06)
    (.join (.step s07)
    (.step s08)))))

end Erdos699.Peaks.EightLarge
