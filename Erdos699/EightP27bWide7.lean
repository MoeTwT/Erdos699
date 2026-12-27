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

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 718334518 14502108001305 1171792 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 384 6400 7680 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 384 7680 8960 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 384 8960 10240 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 384 10240 11520 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 384 11520 12800 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6400) (t:=7680) (u:=384)
      (by decide) (l:=2457600) (h:=2949120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=0) (k:=0) (s:=7680) (t:=8960) (u:=384)
      (by decide) (l:=2949120) (h:=3440640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=384)
      (by decide) (l:=3440640) (h:=3932160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11520) (u:=384)
      (by decide) (l:=3932160) (h:=4423680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12800) (u:=384)
      (by decide) (l:=4423680) (h:=4915200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_4)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
