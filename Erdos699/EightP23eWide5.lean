module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 96 12800 14222 737173638 14337424851556 34 1159842 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 14222 15644 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 15644 17066 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 17066 18488 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 18488 19911 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 19911 21333 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 21333 22755 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 22755 24177 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 24177 25600 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14222) (u:=96)
      (by decide) (l:=1228800) (h:=1365312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=14222) (t:=15644) (u:=96)
      (by decide) (l:=1365312) (h:=1501824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15644) (t:=17066) (u:=96)
      (by decide) (l:=1501824) (h:=1638336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.prune (j:=0) (k:=0) (s:=17066) (t:=18488) (u:=96)
      (by decide) (l:=1638336) (h:=1774848) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18488) (t:=19911) (u:=96)
      (by decide) (l:=1774848) (h:=1911456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=19911) (t:=21333) (u:=96)
      (by decide) (l:=1911456) (h:=2047968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22755) (u:=96)
      (by decide) (l:=2047968) (h:=2184480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22755) (t:=24177) (u:=96)
      (by decide) (l:=2184480) (h:=2320992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.prune (j:=0) (k:=0) (s:=24177) (t:=25600) (u:=96)
      (by decide) (l:=2320992) (h:=2457600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
