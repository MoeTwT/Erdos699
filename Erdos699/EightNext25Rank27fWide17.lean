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

private theorem reduced17 :
    Fast6.ready (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) 233397061 28818196479415 3600000 = true := by
  decide +kernel

private theorem band17_0 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 24576 25941 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band17_1 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 25941 27306 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band17_2 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 27306 28672 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band17_3 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 28672 30037 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band17_4 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 30037 31402 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem band17_5 :
    Fast6.band (Bands.reduced plus4 minus4 479 486)
      (Bands.reduced minus4 plus4 486 479) fees4
      ((minus4.take 486).map Term.w).sum 64 6144 31402 32768 233397061 28818196479415 37 3600000 = true := by
  decide +kernel

private theorem strip17 : Bands.Band plus4 minus4 fees4 0 150994944 201326592 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=24576) (t:=25941) (u:=6144)
      (by decide) (l:=150994944) (h:=159381504) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_0))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=25941) (t:=27306) (u:=6144)
      (by decide) (l:=159381504) (h:=167768064) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_1))
      (Bands.prune (j:=479) (k:=486) (s:=27306) (t:=28672) (u:=6144)
      (by decide) (l:=167768064) (h:=176160768) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_2))))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=28672) (t:=30037) (u:=6144)
      (by decide) (l:=176160768) (h:=184547328) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_3))
      (Bands.join
      (Bands.prune (j:=479) (k:=486) (s:=30037) (t:=31402) (u:=6144)
      (by decide) (l:=184547328) (h:=192933888) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_4))
      (Bands.prune (j:=479) (k:=486) (s:=31402) (t:=32768) (u:=6144)
      (by decide) (l:=192933888) (h:=201326592) rfl rfl plus4Rate479x minus4Rate486x
      (Fast6.endpoints reduced17 band17_5)))))

theorem wide17 : Bands.Band plus4 minus4 fees4 0 150994944 201326592 :=
  strip17

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
