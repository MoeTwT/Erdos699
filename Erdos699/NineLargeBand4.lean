module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 10000000 11111078 = true := by decide +kernel
private theorem s01 : ok 11111078 12345610 = true := by decide +kernel
private theorem s02 : ok 12345610 13717312 = true := by decide +kernel
private theorem s03 : ok 13717312 15241424 = true := by decide +kernel
private theorem s04 : ok 15241424 16934882 = true := by decide +kernel
private theorem s05 : ok 16934882 18816502 = true := by decide +kernel
private theorem s06 : ok 18816502 20000000 = true := by decide +kernel

theorem chain4 : Chain 10000000 20000000 :=
  (.join (.join (.step s00)
    (.join (.step s01)
    (.step s02)))
    (.join (.join (.step s03)
    (.step s04))
    (.join (.step s05)
    (.step s06))))

end Erdos699.Peaks.NineLarge
