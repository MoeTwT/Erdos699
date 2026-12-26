module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 2000000 2333300 = true := by decide +kernel
private theorem band01 : ok 2333300 2722150 = true := by decide +kernel
private theorem band02 : ok 2722150 3175808 = true := by decide +kernel
private theorem band03 : ok 3175808 3705076 = true := by decide +kernel
private theorem band04 : ok 3705076 4322556 = true := by decide +kernel
private theorem band05 : ok 4322556 5042950 = true := by decide +kernel
private theorem band06 : ok 5042950 5883408 = true := by decide +kernel
private theorem band07 : ok 5883408 6863944 = true := by decide +kernel
private theorem band08 : ok 6863944 8007902 = true := by decide +kernel
private theorem band09 : ok 8007902 9342520 = true := by decide +kernel
private theorem band10 : ok 9342520 10000000 = true := by decide +kernel

theorem chain3 : Chain 2000000 10000000 :=
  (.join (.join (.join (.step band00)
    (.step band01))
    (.join (.step band02)
    (.join (.step band03)
    (.step band04))))
    (.join (.join (.step band05)
    (.join (.step band06)
    (.step band07)))
    (.join (.step band08)
    (.join (.step band09)
    (.step band10)))))

end Erdos699.Peaks.FourteenCRT
