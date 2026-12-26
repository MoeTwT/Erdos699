module

public import Erdos699.NineSteps

/-! Six modular certificates per logarithmic interval. -/

@[expose] public section
namespace Erdos699.Peaks.NineLarge

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem s00 : ok 8192 9070 = true := by decide +kernel
private theorem s01 : ok 9070 10044 = true := by decide +kernel
private theorem s02 : ok 10044 11128 = true := by decide +kernel
private theorem s03 : ok 11128 12332 = true := by decide +kernel
private theorem s04 : ok 12332 13670 = true := by decide +kernel
private theorem s05 : ok 13670 15156 = true := by decide +kernel
private theorem s06 : ok 15156 16808 = true := by decide +kernel
private theorem s07 : ok 16808 18642 = true := by decide +kernel
private theorem s08 : ok 18642 20680 = true := by decide +kernel
private theorem s09 : ok 20680 22944 = true := by decide +kernel
private theorem s10 : ok 22944 25460 = true := by decide +kernel
private theorem s11 : ok 25460 28256 = true := by decide +kernel
private theorem s12 : ok 28256 31362 = true := by decide +kernel
private theorem s13 : ok 31362 34814 = true := by decide +kernel
private theorem s14 : ok 34814 38650 = true := by decide +kernel
private theorem s15 : ok 38650 42912 = true := by decide +kernel
private theorem s16 : ok 42912 47648 = true := by decide +kernel
private theorem s17 : ok 47648 52910 = true := by decide +kernel
private theorem s18 : ok 52910 58756 = true := by decide +kernel
private theorem s19 : ok 58756 65252 = true := by decide +kernel
private theorem s20 : ok 65252 72470 = true := by decide +kernel
private theorem s21 : ok 72470 80490 = true := by decide +kernel
private theorem s22 : ok 80490 89400 = true := by decide +kernel
private theorem s23 : ok 89400 99300 = true := by decide +kernel
private theorem s24 : ok 99300 110300 = true := by decide +kernel
private theorem s25 : ok 110300 122522 = true := by decide +kernel
private theorem s26 : ok 122522 136102 = true := by decide +kernel
private theorem s27 : ok 136102 151192 = true := by decide +kernel
private theorem s28 : ok 151192 167958 = true := by decide +kernel
private theorem s29 : ok 167958 186588 = true := by decide +kernel
private theorem s30 : ok 186588 207288 = true := by decide +kernel
private theorem s31 : ok 207288 230288 = true := by decide +kernel
private theorem s32 : ok 230288 255842 = true := by decide +kernel
private theorem s33 : ok 255842 284236 = true := by decide +kernel
private theorem s34 : ok 284236 315784 = true := by decide +kernel
private theorem s35 : ok 315784 350838 = true := by decide +kernel
private theorem s36 : ok 350838 389788 = true := by decide +kernel
private theorem s37 : ok 389788 433064 = true := by decide +kernel
private theorem s38 : ok 433064 481150 = true := by decide +kernel
private theorem s39 : ok 481150 524288 = true := by decide +kernel

theorem chain1 : Chain 8192 524288 :=
  (.join (.join (.join (.join (.join (.step s00)
    (.step s01))
    (.join (.step s02)
    (.join (.step s03)
    (.step s04))))
    (.join (.join (.step s05)
    (.step s06))
    (.join (.step s07)
    (.join (.step s08)
    (.step s09)))))
    (.join (.join (.join (.step s10)
    (.step s11))
    (.join (.step s12)
    (.join (.step s13)
    (.step s14))))
    (.join (.join (.step s15)
    (.step s16))
    (.join (.step s17)
    (.join (.step s18)
    (.step s19))))))
    (.join (.join (.join (.join (.step s20)
    (.step s21))
    (.join (.step s22)
    (.join (.step s23)
    (.step s24))))
    (.join (.join (.step s25)
    (.step s26))
    (.join (.step s27)
    (.join (.step s28)
    (.step s29)))))
    (.join (.join (.join (.step s30)
    (.step s31))
    (.join (.step s32)
    (.join (.step s33)
    (.step s34))))
    (.join (.join (.step s35)
    (.step s36))
    (.join (.step s37)
    (.join (.step s38)
    (.step s39)))))))

end Erdos699.Peaks.NineLarge
