module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 40000000 46666634 = true := by decide +kernel
private theorem band01 : ok 46666634 50000000 = true := by decide +kernel

theorem chain7 : Chain 40000000 50000000 :=
  (.join (.step band00)
    (.step band01))

end Erdos699.Peaks.FourteenCRT
