module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 524288 582510 = true := by decide +kernel
private theorem s01 : ok 582510 647200 = true := by decide +kernel
private theorem s02 : ok 647200 719078 = true := by decide +kernel
private theorem s03 : ok 719078 798942 = true := by decide +kernel
private theorem s04 : ok 798942 887680 = true := by decide +kernel
private theorem s05 : ok 887680 986278 = true := by decide +kernel
private theorem s06 : ok 986278 1095832 = true := by decide +kernel
private theorem s07 : ok 1095832 1217558 = true := by decide +kernel
private theorem s08 : ok 1217558 1352810 = true := by decide +kernel
private theorem s09 : ok 1352810 1503090 = true := by decide +kernel
private theorem s10 : ok 1503090 1670068 = true := by decide +kernel
private theorem s11 : ok 1670068 1855598 = true := by decide +kernel
private theorem s12 : ok 1855598 2000000 = true := by decide +kernel

theorem chain2 : Chain 524288 2000000 :=
  (.join (.join (.join (.step s00)
    (.join (.step s01)
    (.step s02)))
    (.join (.step s03)
    (.join (.step s04)
    (.step s05))))
    (.join (.join (.step s06)
    (.join (.step s07)
    (.step s08)))
    (.join (.join (.step s09)
    (.step s10))
    (.join (.step s11)
    (.step s12)))))

end Erdos699.Peaks.NineLarge
