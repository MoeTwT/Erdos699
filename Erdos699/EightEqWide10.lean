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

private theorem plus4Rate262x :
    Bands.exactRates (plus4.take 262) = true := by
  decide +kernel

private theorem minus4Rate279x :
    Bands.exactRates (minus4.take 279) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 262 279)
      (Bands.reduced minus4 plus4 279 262) 803116565 15726064665262 162027 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 262 279)
      (Bands.reduced minus4 plus4 279 262) fees4
      ((minus4.take 279).map Term.w).sum 54 5120 5120 6400 803116565 15726064665262 30 162027 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 262 279)
      (Bands.reduced minus4 plus4 279 262) fees4
      ((minus4.take 279).map Term.w).sum 56 5120 6400 7680 803116565 15726064665262 31 162027 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 262 279)
      (Bands.reduced minus4 plus4 279 262) fees4
      ((minus4.take 279).map Term.w).sum 56 5120 7680 8960 803116565 15726064665262 31 162027 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 262 279)
      (Bands.reduced minus4 plus4 279 262) fees4
      ((minus4.take 279).map Term.w).sum 56 5120 8960 10240 803116565 15726064665262 31 162027 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 26214400 52428800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=262) (k:=279) (s:=5120) (t:=6400) (u:=5120)
      (by decide) (l:=26214400) (h:=32768000) rfl rfl plus4Rate262x minus4Rate279x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=262) (k:=279) (s:=6400) (t:=7680) (u:=5120)
      (by decide) (l:=32768000) (h:=39321600) rfl rfl plus4Rate262x minus4Rate279x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=262) (k:=279) (s:=7680) (t:=8960) (u:=5120)
      (by decide) (l:=39321600) (h:=45875200) rfl rfl plus4Rate262x minus4Rate279x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=262) (k:=279) (s:=8960) (t:=10240) (u:=5120)
      (by decide) (l:=45875200) (h:=52428800) rfl rfl plus4Rate262x minus4Rate279x
      (Fast6.endpoints reduced10 band10_3))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 26214400 52428800 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
