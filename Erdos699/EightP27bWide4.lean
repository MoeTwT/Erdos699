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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 718334518 14502108001305 1171792 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 40 7680 8960 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 40 8960 10240 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 40 10240 11520 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 40 11520 12800 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 40 12800 14080 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 40 14080 15360 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 307200 614400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=7680) (t:=8960) (u:=40)
      (by decide) (l:=307200) (h:=358400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=40)
      (by decide) (l:=358400) (h:=409600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11520) (u:=40)
      (by decide) (l:=409600) (h:=460800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12800) (u:=40)
      (by decide) (l:=460800) (h:=512000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14080) (u:=40)
      (by decide) (l:=512000) (h:=563200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=14080) (t:=15360) (u:=40)
      (by decide) (l:=563200) (h:=614400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 307200 614400 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
