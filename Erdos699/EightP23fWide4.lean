module

public import Erdos699.EightP23fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1142519080 21020995971579 1176000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 15360 16756 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 16756 18152 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 18152 19549 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 19549 20945 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 20945 22341 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 22341 23738 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 23738 25134 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 80 25134 26530 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 80 26530 27927 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 80 27927 29323 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band4_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 80 29323 30720 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=80)
      (by decide) (l:=1228800) (h:=1340480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=80)
      (by decide) (l:=1340480) (h:=1452160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=80)
      (by decide) (l:=1452160) (h:=1563920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=80)
      (by decide) (l:=1563920) (h:=1675600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=80)
      (by decide) (l:=1675600) (h:=1787280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=80)
      (by decide) (l:=1787280) (h:=1899040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=80)
      (by decide) (l:=1899040) (h:=2010720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=80)
      (by decide) (l:=2010720) (h:=2122400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=80)
      (by decide) (l:=2122400) (h:=2234160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=80)
      (by decide) (l:=2234160) (h:=2345840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=80)
      (by decide) (l:=2345840) (h:=2457600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_10))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
