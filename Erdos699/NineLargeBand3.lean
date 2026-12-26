module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 2000000 2222190 = true := by decide +kernel
private theorem s01 : ok 2222190 2469068 = true := by decide +kernel
private theorem s02 : ok 2469068 2743376 = true := by decide +kernel
private theorem s03 : ok 2743376 3048162 = true := by decide +kernel
private theorem s04 : ok 3048162 3386814 = true := by decide +kernel
private theorem s05 : ok 3386814 3763094 = true := by decide +kernel
private theorem s06 : ok 3763094 4181182 = true := by decide +kernel
private theorem s07 : ok 4181182 4645724 = true := by decide +kernel
private theorem s08 : ok 4645724 5161882 = true := by decide +kernel
private theorem s09 : ok 5161882 5735392 = true := by decide +kernel
private theorem s10 : ok 5735392 6372624 = true := by decide +kernel
private theorem s11 : ok 6372624 7080660 = true := by decide +kernel
private theorem s12 : ok 7080660 7867368 = true := by decide +kernel
private theorem s13 : ok 7867368 8741488 = true := by decide +kernel
private theorem s14 : ok 8741488 9712732 = true := by decide +kernel
private theorem s15 : ok 9712732 10000000 = true := by decide +kernel

theorem chain3 : Chain 2000000 10000000 :=
  (.join (.join (.join (.join (.step s00)
    (.step s01))
    (.join (.step s02)
    (.step s03)))
    (.join (.join (.step s04)
    (.step s05))
    (.join (.step s06)
    (.step s07))))
    (.join (.join (.join (.step s08)
    (.step s09))
    (.join (.step s10)
    (.step s11)))
    (.join (.join (.step s12)
    (.step s13))
    (.join (.step s14)
    (.step s15)))))

end Erdos699.Peaks.NineLarge
