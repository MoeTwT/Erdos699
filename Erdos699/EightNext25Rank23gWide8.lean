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

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 24576 25941 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 25941 27306 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 27306 28672 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 28672 30037 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 30037 31402 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 31402 32768 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 32768 34133 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 34133 35498 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 35498 36864 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 6291456 9437184 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=256)
      (by decide) (l:=6291456) (h:=6640896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=256)
      (by decide) (l:=6640896) (h:=6990336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=256)
      (by decide) (l:=6990336) (h:=7340032) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=256)
      (by decide) (l:=7340032) (h:=7689472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=256)
      (by decide) (l:=7689472) (h:=8038912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=256)
      (by decide) (l:=8038912) (h:=8388608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32768) (t:=34133) (u:=256)
      (by decide) (l:=8388608) (h:=8738048) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=34133) (t:=35498) (u:=256)
      (by decide) (l:=8738048) (h:=9087488) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.prune (j:=0) (k:=0) (s:=35498) (t:=36864) (u:=256)
      (by decide) (l:=9087488) (h:=9437184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_8))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 6291456 9437184 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
