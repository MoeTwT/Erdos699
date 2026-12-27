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

private theorem plus4Rate54x :
    Bands.exactRates (plus4.take 54) = true := by
  decide +kernel

private theorem minus4Rate38x :
    Bands.exactRates (minus4.take 38) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) 1495075476 17363603217087 162027 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) fees4
      ((minus4.take 38).map Term.w).sum 53 1024 6400 7680 1495075476 17363603217087 31 162027 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) fees4
      ((minus4.take 38).map Term.w).sum 54 1024 7680 8960 1495075476 17363603217087 31 162027 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) fees4
      ((minus4.take 38).map Term.w).sum 54 1024 8960 10240 1495075476 17363603217087 31 162027 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) fees4
      ((minus4.take 38).map Term.w).sum 54 1024 10240 11520 1495075476 17363603217087 31 162027 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 54 38)
      (Bands.reduced minus4 plus4 38 54) fees4
      ((minus4.take 38).map Term.w).sum 54 1024 11520 12800 1495075476 17363603217087 31 162027 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 6553600 13107200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=54) (k:=38) (s:=6400) (t:=7680) (u:=1024)
      (by decide) (l:=6553600) (h:=7864320) rfl rfl plus4Rate54x minus4Rate38x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=54) (k:=38) (s:=7680) (t:=8960) (u:=1024)
      (by decide) (l:=7864320) (h:=9175040) rfl rfl plus4Rate54x minus4Rate38x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=54) (k:=38) (s:=8960) (t:=10240) (u:=1024)
      (by decide) (l:=9175040) (h:=10485760) rfl rfl plus4Rate54x minus4Rate38x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=54) (k:=38) (s:=10240) (t:=11520) (u:=1024)
      (by decide) (l:=10485760) (h:=11796480) rfl rfl plus4Rate54x minus4Rate38x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=54) (k:=38) (s:=11520) (t:=12800) (u:=1024)
      (by decide) (l:=11796480) (h:=13107200) rfl rfl plus4Rate54x minus4Rate38x
      (Fast6.endpoints reduced8 band8_4)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 6553600 13107200 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
