module

public import Erdos699.EightEarlySteps

/-! Twelve ordered pairs on each logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.EightLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 8192 9520 = true := by decide +kernel
private theorem s01 : ok 9520 11070 = true := by decide +kernel
private theorem s02 : ok 11070 12878 = true := by decide +kernel
private theorem s03 : ok 12878 14987 = true := by decide +kernel
private theorem s04 : ok 14987 17448 = true := by decide +kernel
private theorem s05 : ok 17448 20320 = true := by decide +kernel
private theorem s06 : ok 20320 23670 = true := by decide +kernel
private theorem s07 : ok 23670 27578 = true := by decide +kernel
private theorem s08 : ok 27578 32137 = true := by decide +kernel
private theorem s09 : ok 32137 37456 = true := by decide +kernel
private theorem s10 : ok 37456 43662 = true := by decide +kernel
private theorem s11 : ok 43662 50902 = true := by decide +kernel
private theorem s12 : ok 50902 59349 = true := by decide +kernel
private theorem s13 : ok 59349 69203 = true := by decide +kernel
private theorem s14 : ok 69203 80700 = true := by decide +kernel
private theorem s15 : ok 80700 94113 = true := by decide +kernel
private theorem s16 : ok 94113 109762 = true := by decide +kernel
private theorem s17 : ok 109762 128019 = true := by decide +kernel
private theorem s18 : ok 128019 149319 = true := by decide +kernel
private theorem s19 : ok 149319 174168 = true := by decide +kernel
private theorem s20 : ok 174168 203160 = true := by decide +kernel
private theorem s21 : ok 203160 236984 = true := by decide +kernel
private theorem s22 : ok 236984 276444 = true := by decide +kernel
private theorem s23 : ok 276444 322481 = true := by decide +kernel
private theorem s24 : ok 322481 376191 = true := by decide +kernel
private theorem s25 : ok 376191 438852 = true := by decide +kernel
private theorem s26 : ok 438852 511957 = true := by decide +kernel
private theorem s27 : ok 511957 524288 = true := by decide +kernel

theorem chain1 : Chain 8192 524288 :=
  (.join (.join (.join (.join (.step s00)
    (.join (.step s01)
    (.step s02)))
    (.join (.join (.step s03)
    (.step s04))
    (.join (.step s05)
    (.step s06))))
    (.join (.join (.step s07)
    (.join (.step s08)
    (.step s09)))
    (.join (.join (.step s10)
    (.step s11))
    (.join (.step s12)
    (.step s13)))))
    (.join (.join (.join (.step s14)
    (.join (.step s15)
    (.step s16)))
    (.join (.join (.step s17)
    (.step s18))
    (.join (.step s19)
    (.step s20))))
    (.join (.join (.step s21)
    (.join (.step s22)
    (.step s23)))
    (.join (.join (.step s24)
    (.step s25))
    (.join (.step s26)
    (.step s27))))))

end Erdos699.Peaks.EightLarge
