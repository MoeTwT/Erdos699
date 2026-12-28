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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 24576 25941 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 25941 27306 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 27306 28672 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 28672 30037 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 30037 31402 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 31402 32768 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 32768 34133 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 34133 35498 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 35498 36864 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 393216 589824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=16)
      (by decide) (l:=393216) (h:=415056) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=16)
      (by decide) (l:=415056) (h:=436896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=16)
      (by decide) (l:=436896) (h:=458752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=16)
      (by decide) (l:=458752) (h:=480592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=16)
      (by decide) (l:=480592) (h:=502432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=16)
      (by decide) (l:=502432) (h:=524288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32768) (t:=34133) (u:=16)
      (by decide) (l:=524288) (h:=546128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=34133) (t:=35498) (u:=16)
      (by decide) (l:=546128) (h:=567968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))
      (Bands.prune (j:=0) (k:=0) (s:=35498) (t:=36864) (u:=16)
      (by decide) (l:=567968) (h:=589824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 393216 589824 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
