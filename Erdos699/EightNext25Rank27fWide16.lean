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

private theorem plus4Rate479x :
    Bands.exactRates (plus4.take 479) = true := by
  decide +kernel

private theorem minus4Rate486x :
    Bands.exactRates (minus4.take 486) = true := by
  decide +kernel

private theorem reduced16 :
    Fast6.ready (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) 233397061 28818196479415 3600000 = true := by
  decide +kernel

private theorem band16_0 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 62 6144 16384 17749 233397061 28818196479415 36 3600000 = true := by
  decide +kernel

private theorem band16_1 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 63 6144 17749 19114 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band16_2 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 63 6144 19114 20480 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band16_3 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 63 6144 20480 21845 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band16_4 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 21845 23210 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band16_5 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 23210 24576 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem strip16 : Bands.Band plus4 minus4 fees4 0 100663296 150994944 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=16384) (t:=17749) (u:=6144)
      (by decide) (l:=100663296) (h:=109049856) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_0))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=17749) (t:=19114) (u:=6144)
      (by decide) (l:=109049856) (h:=117436416) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_1))
      (Bands.prune (j:=479) (k:=486) (s:=19114) (t:=20480) (u:=6144)
      (by decide) (l:=117436416) (h:=125829120) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_2))))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=20480) (t:=21845) (u:=6144)
      (by decide) (l:=125829120) (h:=134215680) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_3))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=21845) (t:=23210) (u:=6144)
      (by decide) (l:=134215680) (h:=142602240) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_4))
      (Bands.prune (j:=479) (k:=486) (s:=23210) (t:=24576) (u:=6144)
      (by decide) (l:=142602240) (h:=150994944) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced16 band16_5)))))

theorem wide16 : Bands.Band plus4 minus4 fees4 0 100663296 150994944 :=
  strip16

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
