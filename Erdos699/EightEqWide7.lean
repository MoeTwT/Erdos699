module

public import Erdos699.EightEqWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate23x :
    Bands.exactRates (plus4.take 23) = true := by
  decide +kernel

private theorem minus4Rate15x :
    Bands.exactRates (minus4.take 15) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 23 15)
      (Bands.reduced minus4 plus4 15 23) 1757043802 17557386916862 162027 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 23 15)
      (Bands.reduced minus4 plus4 15 23) fees4
      ((minus4.take 15).map Term.w).sum 51 640 5120 6400 1757043802 17557386916862 30 162027 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 23 15)
      (Bands.reduced minus4 plus4 15 23) fees4
      ((minus4.take 15).map Term.w).sum 53 640 6400 7680 1757043802 17557386916862 31 162027 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 23 15)
      (Bands.reduced minus4 plus4 15 23) fees4
      ((minus4.take 15).map Term.w).sum 53 640 7680 8960 1757043802 17557386916862 31 162027 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 23 15)
      (Bands.reduced minus4 plus4 15 23) fees4
      ((minus4.take 15).map Term.w).sum 53 640 8960 10240 1757043802 17557386916862 31 162027 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 3276800 6553600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=23) (k:=15) (s:=5120) (t:=6400) (u:=640)
      (by decide) (l:=3276800) (h:=4096000) rfl rfl plus4Rate23x minus4Rate15x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=23) (k:=15) (s:=6400) (t:=7680) (u:=640)
      (by decide) (l:=4096000) (h:=4915200) rfl rfl plus4Rate23x minus4Rate15x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=23) (k:=15) (s:=7680) (t:=8960) (u:=640)
      (by decide) (l:=4915200) (h:=5734400) rfl rfl plus4Rate23x minus4Rate15x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=23) (k:=15) (s:=8960) (t:=10240) (u:=640)
      (by decide) (l:=5734400) (h:=6553600) rfl rfl plus4Rate23x minus4Rate15x
      (Fast6.endpoints reduced7 band7_3))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 3276800 6553600 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
