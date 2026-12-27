module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate367x :
    Bands.exactRates (plus4.take 367) = true := by
  decide +kernel

private theorem minus4Rate386x :
    Bands.exactRates (minus4.take 386) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) 358499226 15726945481685 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 58 2560 7680 8960 358499226 15726945481685 34 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 58 2560 8960 10240 358499226 15726945481685 34 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 58 2560 10240 11520 358499226 15726945481685 34 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 58 2560 11520 12800 358499226 15726945481685 34 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 59 2560 12800 14080 358499226 15726945481685 34 1176000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 367 386)
      (Bands.reduced minus4 plus4 386 367) fees4
      ((minus4.take 386).map Term.w).sum 60 2560 14080 15360 358499226 15726945481685 35 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=367) (k:=386) (s:=7680) (t:=8960) (u:=2560)
      (by decide) (l:=19660800) (h:=22937600) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=367) (k:=386) (s:=8960) (t:=10240) (u:=2560)
      (by decide) (l:=22937600) (h:=26214400) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=367) (k:=386) (s:=10240) (t:=11520) (u:=2560)
      (by decide) (l:=26214400) (h:=29491200) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.prune (j:=367) (k:=386) (s:=11520) (t:=12800) (u:=2560)
      (by decide) (l:=29491200) (h:=32768000) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.join
      (Bands.prune (j:=367) (k:=386) (s:=12800) (t:=14080) (u:=2560)
      (by decide) (l:=32768000) (h:=36044800) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=367) (k:=386) (s:=14080) (t:=15360) (u:=2560)
      (by decide) (l:=36044800) (h:=39321600) rfl rfl plus4Rate367x minus4Rate386x
      (Fast6.endpoints reduced10 band10_5)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
