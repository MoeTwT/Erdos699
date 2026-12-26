module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 524288 611636 = true := by decide +kernel
private theorem band01 : ok 611636 713542 = true := by decide +kernel
private theorem band02 : ok 713542 832432 = true := by decide +kernel
private theorem band03 : ok 832432 971138 = true := by decide +kernel
private theorem band04 : ok 971138 1132962 = true := by decide +kernel
private theorem band05 : ok 1132962 1321756 = true := by decide +kernel
private theorem band06 : ok 1321756 1542016 = true := by decide +kernel
private theorem band07 : ok 1542016 1798986 = true := by decide +kernel
private theorem band08 : ok 1798986 2000000 = true := by decide +kernel

theorem chain2 : Chain 524288 2000000 :=
  (.join (.join (.join (.step band00)
    (.step band01))
    (.join (.step band02)
    (.step band03)))
    (.join (.join (.step band04)
    (.step band05))
    (.join (.step band06)
    (.join (.step band07)
    (.step band08)))))

end Erdos699.Peaks.FourteenCRT
