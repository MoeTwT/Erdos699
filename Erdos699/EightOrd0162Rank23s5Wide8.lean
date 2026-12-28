module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate482x :
    Bands.exactRates (plus4.take 482) = true := by
  decide +kernel

private theorem minus4Rate473x :
    Bands.exactRates (minus4.take 473) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) 329444869 35317715304546 3600000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 20480 21942 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 21942 23405 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 23405 24868 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 24868 26331 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 26331 27794 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 27794 29257 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 29257 30720 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 63 4096 30720 32182 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 64 4096 32182 33645 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 64 4096 33645 35108 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 64 4096 35108 36571 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_11 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 64 4096 36571 38034 329444869 35317715304546 37 3600000 = true := by
  decide +kernel

private theorem band8_12 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 65 4096 38034 39497 329444869 35317715304546 38 3600000 = true := by
  decide +kernel

private theorem band8_13 :
    Fast6.band (Bands.reduced plus4 minus4 482 473)
      (Bands.reduced minus4 plus4 473 482) fees4
      ((minus4.take 473).map Term.w).sum 65 4096 39497 40960 329444869 35317715304546 38 3600000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 83886080 167772160 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=20480) (t:=21942) (u:=4096)
      (by decide) (l:=83886080) (h:=89874432) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=21942) (t:=23405) (u:=4096)
      (by decide) (l:=89874432) (h:=95866880) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=482) (k:=473) (s:=23405) (t:=24868) (u:=4096)
      (by decide) (l:=95866880) (h:=101859328) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=24868) (t:=26331) (u:=4096)
      (by decide) (l:=101859328) (h:=107851776) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=482) (k:=473) (s:=26331) (t:=27794) (u:=4096)
      (by decide) (l:=107851776) (h:=113844224) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_4)))
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=27794) (t:=29257) (u:=4096)
      (by decide) (l:=113844224) (h:=119836672) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.prune (j:=482) (k:=473) (s:=29257) (t:=30720) (u:=4096)
      (by decide) (l:=119836672) (h:=125829120) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=30720) (t:=32182) (u:=4096)
      (by decide) (l:=125829120) (h:=131817472) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=32182) (t:=33645) (u:=4096)
      (by decide) (l:=131817472) (h:=137809920) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.prune (j:=482) (k:=473) (s:=33645) (t:=35108) (u:=4096)
      (by decide) (l:=137809920) (h:=143802368) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=35108) (t:=36571) (u:=4096)
      (by decide) (l:=143802368) (h:=149794816) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_10))
      (Bands.prune (j:=482) (k:=473) (s:=36571) (t:=38034) (u:=4096)
      (by decide) (l:=149794816) (h:=155787264) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_11)))
      (Bands.join
      (Bands.prune (j:=482) (k:=473) (s:=38034) (t:=39497) (u:=4096)
      (by decide) (l:=155787264) (h:=161779712) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_12))
      (Bands.prune (j:=482) (k:=473) (s:=39497) (t:=40960) (u:=4096)
      (by decide) (l:=161779712) (h:=167772160) rfl rfl plus4Rate482x minus4Rate473x
      (Fast6.endpoints reduced8 band8_13))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 83886080 167772160 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
