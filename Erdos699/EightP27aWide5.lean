module

public import Erdos699.EightP27aWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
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
      (Bands.reduced minus4 plus4 0 0) 1182003615 23643449483831 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 12800 14222 1182003615 23643449483831 34 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 14222 15644 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 15644 17066 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 17066 18488 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 18488 19911 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 19911 21333 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 21333 22755 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 22755 24177 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 24177 25600 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 3276800 6553600 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14222) (u:=256)
      (by decide) (l:=3276800) (h:=3640832) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=14222) (t:=15644) (u:=256)
      (by decide) (l:=3640832) (h:=4004864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15644) (t:=17066) (u:=256)
      (by decide) (l:=4004864) (h:=4368896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.prune (j:=0) (k:=0) (s:=17066) (t:=18488) (u:=256)
      (by decide) (l:=4368896) (h:=4732928) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18488) (t:=19911) (u:=256)
      (by decide) (l:=4732928) (h:=5097216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=19911) (t:=21333) (u:=256)
      (by decide) (l:=5097216) (h:=5461248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22755) (u:=256)
      (by decide) (l:=5461248) (h:=5825280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22755) (t:=24177) (u:=256)
      (by decide) (l:=5825280) (h:=6189312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.prune (j:=0) (k:=0) (s:=24177) (t:=25600) (u:=256)
      (by decide) (l:=6189312) (h:=6553600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 3276800 6553600 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
