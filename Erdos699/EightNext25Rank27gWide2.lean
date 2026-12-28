module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 557334255 22078072664613 2560000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 12288 13653 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 13653 15018 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 15018 16384 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 16384 17749 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 17749 19114 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 19114 20480 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 20480 21845 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 96 21845 23210 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 96 23210 24576 557334255 22078072664613 36 2560000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 1179648 2359296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=96)
      (by decide) (l:=1179648) (h:=1310688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=96)
      (by decide) (l:=1310688) (h:=1441728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=96)
      (by decide) (l:=1441728) (h:=1572864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=96)
      (by decide) (l:=1572864) (h:=1703904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=96)
      (by decide) (l:=1703904) (h:=1834944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=96)
      (by decide) (l:=1834944) (h:=1966080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=96)
      (by decide) (l:=1966080) (h:=2097120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=96)
      (by decide) (l:=2097120) (h:=2228160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=96)
      (by decide) (l:=2228160) (h:=2359296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 1179648 2359296 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
