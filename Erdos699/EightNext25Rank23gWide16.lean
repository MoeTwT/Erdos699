module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate532x :
    Bands.exactRates (plus4.take 532) = true := by
  decide +kernel

private theorem minus4Rate560x :
    Bands.exactRates (minus4.take 560) = true := by
  decide +kernel

private theorem reduced16 :
    Fast6.ready (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) 283612508 31760035586797 3600000 = true := by
  decide +kernel

private theorem band16_0 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 63 4096 24576 25941 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_1 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 63 4096 25941 27306 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_2 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 63 4096 27306 28672 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_3 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 63 4096 28672 30037 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_4 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 63 4096 30037 31402 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_5 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 64 4096 31402 32768 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_6 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 64 4096 32768 34133 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_7 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 64 4096 34133 35498 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem band16_8 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 64 4096 35498 36864 283612508 31760035586797 37 3600000 = true := by
  decide +kernel

private theorem strip16 : Bands.Band plus4 minus4 fees4 0 100663296 150994944 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=24576) (t:=25941) (u:=4096)
      (by decide) (l:=100663296) (h:=106254336) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_0))
      (Bands.prune (j:=532) (k:=560) (s:=25941) (t:=27306) (u:=4096)
      (by decide) (l:=106254336) (h:=111845376) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_1)))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=27306) (t:=28672) (u:=4096)
      (by decide) (l:=111845376) (h:=117440512) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_2))
      (Bands.prune (j:=532) (k:=560) (s:=28672) (t:=30037) (u:=4096)
      (by decide) (l:=117440512) (h:=123031552) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=30037) (t:=31402) (u:=4096)
      (by decide) (l:=123031552) (h:=128622592) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_4))
      (Bands.prune (j:=532) (k:=560) (s:=31402) (t:=32768) (u:=4096)
      (by decide) (l:=128622592) (h:=134217728) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_5)))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=32768) (t:=34133) (u:=4096)
      (by decide) (l:=134217728) (h:=139808768) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_6))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=34133) (t:=35498) (u:=4096)
      (by decide) (l:=139808768) (h:=145399808) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_7))
      (Bands.prune (j:=532) (k:=560) (s:=35498) (t:=36864) (u:=4096)
      (by decide) (l:=145399808) (h:=150994944) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced16 band16_8))))))

theorem wide16 : Bands.Band plus4 minus4 fees4 0 100663296 150994944 :=
  strip16

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
