module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 10000000 11666634 = true := by decide +kernel
private theorem band01 : ok 11666634 13611040 = true := by decide +kernel
private theorem band02 : ok 13611040 15879514 = true := by decide +kernel
private theorem band03 : ok 15879514 18526066 = true := by decide +kernel
private theorem band04 : ok 18526066 20000000 = true := by decide +kernel

theorem chain4 : Chain 10000000 20000000 :=
  (.join (.join (.step band00)
    (.step band01))
    (.join (.step band02)
    (.join (.step band03)
    (.step band04))))

end Erdos699.Peaks.FourteenCRT
