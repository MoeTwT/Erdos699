module

public import Erdos699.FourteenSteps

/-! Six certified peak comparisons per interval. -/

@[expose] public section
namespace Erdos699.Peaks.FourteenCRT

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem band00 : ok 8192 9524 = true := by decide +kernel
private theorem band01 : ok 9524 11078 = true := by decide +kernel
private theorem band02 : ok 11078 12892 = true := by decide +kernel
private theorem band03 : ok 12892 15008 = true := by decide +kernel
private theorem band04 : ok 15008 17476 = true := by decide +kernel
private theorem band05 : ok 17476 20356 = true := by decide +kernel
private theorem band06 : ok 20356 23716 = true := by decide +kernel
private theorem band07 : ok 23716 27636 = true := by decide +kernel
private theorem band08 : ok 27636 32210 = true := by decide +kernel
private theorem band09 : ok 32210 37546 = true := by decide +kernel
private theorem band10 : ok 37546 43770 = true := by decide +kernel
private theorem band11 : ok 43770 51032 = true := by decide +kernel
private theorem band12 : ok 51032 59504 = true := by decide +kernel
private theorem band13 : ok 59504 69388 = true := by decide +kernel
private theorem band14 : ok 69388 80920 = true := by decide +kernel
private theorem band15 : ok 80920 94374 = true := by decide +kernel
private theorem band16 : ok 94374 110070 = true := by decide +kernel
private theorem band17 : ok 110070 128382 = true := by decide +kernel
private theorem band18 : ok 128382 149746 = true := by decide +kernel
private theorem band19 : ok 149746 174670 = true := by decide +kernel
private theorem band20 : ok 174670 203748 = true := by decide +kernel
private theorem band21 : ok 203748 237674 = true := by decide +kernel
private theorem band22 : ok 237674 277254 = true := by decide +kernel
private theorem band23 : ok 277254 323430 = true := by decide +kernel
private theorem band24 : ok 323430 377302 = true := by decide +kernel
private theorem band25 : ok 377302 440152 = true := by decide +kernel
private theorem band26 : ok 440152 513478 = true := by decide +kernel
private theorem band27 : ok 513478 524288 = true := by decide +kernel

theorem chain1 : Chain 8192 524288 :=
  (.join (.join (.join (.join (.step band00)
    (.join (.step band01)
    (.step band02)))
    (.join (.join (.step band03)
    (.step band04))
    (.join (.step band05)
    (.step band06))))
    (.join (.join (.step band07)
    (.join (.step band08)
    (.step band09)))
    (.join (.join (.step band10)
    (.step band11))
    (.join (.step band12)
    (.step band13)))))
    (.join (.join (.join (.step band14)
    (.join (.step band15)
    (.step band16)))
    (.join (.join (.step band17)
    (.step band18))
    (.join (.step band19)
    (.step band20))))
    (.join (.join (.step band21)
    (.join (.step band22)
    (.step band23)))
    (.join (.join (.step band24)
    (.step band25))
    (.join (.step band26)
    (.step band27))))))

end Erdos699.Peaks.FourteenCRT
