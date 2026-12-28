module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate222x :
    Bands.exactRates (plus4.take 222) = true := by
  decide +kernel

private theorem minus4Rate323x :
    Bands.exactRates (minus4.take 323) = true := by
  decide +kernel

private theorem reduced15 :
    Fast6.ready (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) 304366150 29116053623153 3600000 = true := by
  decide +kernel

private theorem band15_0 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 24576 25941 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band15_1 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 25941 27306 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band15_2 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 27306 28672 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band15_3 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 28672 30037 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band15_4 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 30037 31402 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band15_5 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 31402 32768 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem strip15 : Bands.Band plus4 minus4 fees4 0 75497472 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=24576) (t:=25941) (u:=3072)
      (by decide) (l:=75497472) (h:=79690752) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_0))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=25941) (t:=27306) (u:=3072)
      (by decide) (l:=79690752) (h:=83884032) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_1))
      (Bands.prune (j:=222) (k:=323) (s:=27306) (t:=28672) (u:=3072)
      (by decide) (l:=83884032) (h:=88080384) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_2))))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=28672) (t:=30037) (u:=3072)
      (by decide) (l:=88080384) (h:=92273664) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_3))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=30037) (t:=31402) (u:=3072)
      (by decide) (l:=92273664) (h:=96466944) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_4))
      (Bands.prune (j:=222) (k:=323) (s:=31402) (t:=32768) (u:=3072)
      (by decide) (l:=96466944) (h:=100663296) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced15 band15_5)))))

theorem wide15 : Bands.Band plus4 minus4 fees4 0 75497472 100663296 :=
  strip15

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
