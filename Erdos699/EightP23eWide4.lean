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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 48 12800 14222 737173638 14337424851556 34 1159842 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 14222 15644 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 15644 17066 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 17066 18488 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 18488 19911 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 19911 21333 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 48 21333 22755 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 48 22755 24177 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 48 24177 25600 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14222) (u:=48)
      (by decide) (l:=614400) (h:=682656) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=14222) (t:=15644) (u:=48)
      (by decide) (l:=682656) (h:=750912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15644) (t:=17066) (u:=48)
      (by decide) (l:=750912) (h:=819168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.prune (j:=0) (k:=0) (s:=17066) (t:=18488) (u:=48)
      (by decide) (l:=819168) (h:=887424) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18488) (t:=19911) (u:=48)
      (by decide) (l:=887424) (h:=955728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=19911) (t:=21333) (u:=48)
      (by decide) (l:=955728) (h:=1023984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22755) (u:=48)
      (by decide) (l:=1023984) (h:=1092240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22755) (t:=24177) (u:=48)
      (by decide) (l:=1092240) (h:=1160496) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))
      (Bands.prune (j:=0) (k:=0) (s:=24177) (t:=25600) (u:=48)
      (by decide) (l:=1160496) (h:=1228800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
