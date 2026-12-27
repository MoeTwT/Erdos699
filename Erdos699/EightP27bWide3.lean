module

public import Erdos699.EightP27bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 718334518 14502108001305 1171792 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 20 7680 8960 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 20 8960 10240 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 20 10240 11520 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 20 11520 12800 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 20 12800 14080 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 20 14080 15360 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 153600 307200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=7680) (t:=8960) (u:=20)
      (by decide) (l:=153600) (h:=179200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=20)
      (by decide) (l:=179200) (h:=204800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11520) (u:=20)
      (by decide) (l:=204800) (h:=230400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12800) (u:=20)
      (by decide) (l:=230400) (h:=256000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14080) (u:=20)
      (by decide) (l:=256000) (h:=281600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=14080) (t:=15360) (u:=20)
      (by decide) (l:=281600) (h:=307200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5)))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 153600 307200 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
