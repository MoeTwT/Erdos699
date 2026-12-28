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

private theorem plus4Rate153x :
    Bands.exactRates (plus4.take 153) = true := by
  decide +kernel

private theorem minus4Rate284x :
    Bands.exactRates (minus4.take 284) = true := by
  decide +kernel

private theorem reduced14 :
    Fast6.ready (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) 426065850 32141835247823 3600000 = true := by
  decide +kernel

private theorem band14_0 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 62 2048 24576 25941 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_1 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 62 2048 25941 27306 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_2 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 62 2048 27306 28672 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_3 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 62 2048 28672 30037 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_4 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 62 2048 30037 31402 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_5 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 63 2048 31402 32768 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_6 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 63 2048 32768 34133 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_7 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 63 2048 34133 35498 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem band14_8 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 63 2048 35498 36864 426065850 32141835247823 37 3600000 = true := by
  decide +kernel

private theorem strip14 : Bands.Band plus4 minus4 fees4 0 50331648 75497472 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=24576) (t:=25941) (u:=2048)
      (by decide) (l:=50331648) (h:=53127168) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_0))
      (Bands.prune (j:=153) (k:=284) (s:=25941) (t:=27306) (u:=2048)
      (by decide) (l:=53127168) (h:=55922688) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_1)))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=27306) (t:=28672) (u:=2048)
      (by decide) (l:=55922688) (h:=58720256) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_2))
      (Bands.prune (j:=153) (k:=284) (s:=28672) (t:=30037) (u:=2048)
      (by decide) (l:=58720256) (h:=61515776) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=30037) (t:=31402) (u:=2048)
      (by decide) (l:=61515776) (h:=64311296) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_4))
      (Bands.prune (j:=153) (k:=284) (s:=31402) (t:=32768) (u:=2048)
      (by decide) (l:=64311296) (h:=67108864) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_5)))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=32768) (t:=34133) (u:=2048)
      (by decide) (l:=67108864) (h:=69904384) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_6))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=34133) (t:=35498) (u:=2048)
      (by decide) (l:=69904384) (h:=72699904) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_7))
      (Bands.prune (j:=153) (k:=284) (s:=35498) (t:=36864) (u:=2048)
      (by decide) (l:=72699904) (h:=75497472) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced14 band14_8))))))

theorem wide14 : Bands.Band plus4 minus4 fees4 0 50331648 75497472 :=
  strip14

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
