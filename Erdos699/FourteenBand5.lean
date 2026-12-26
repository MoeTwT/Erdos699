module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 20000000 23333300 = true := by decide +kernel
private theorem band01 : ok 23333300 27222150 = true := by decide +kernel
private theorem band02 : ok 27222150 30000000 = true := by decide +kernel

theorem chain5 : Chain 20000000 30000000 :=
  (.join (.step band00)
    (.join (.step band01)
    (.step band02)))

end Erdos699.Peaks.FourteenCRT
