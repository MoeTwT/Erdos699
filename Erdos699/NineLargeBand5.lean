module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 20000000 22222190 = true := by decide +kernel
private theorem s01 : ok 22222190 24691290 = true := by decide +kernel
private theorem s02 : ok 24691290 27434734 = true := by decide +kernel
private theorem s03 : ok 27434734 30000000 = true := by decide +kernel

theorem chain5 : Chain 20000000 30000000 :=
  (.join (.join (.step s00)
    (.step s01))
    (.join (.step s02)
    (.step s03)))

end Erdos699.Peaks.NineLarge
