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

private theorem plus4Rate1210x :
    Bands.exactRates (plus4.take 1210) = true := by
  decide +kernel

private theorem minus4Rate1125x :
    Bands.exactRates (minus4.take 1125) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) 86507578 12021869409010 1159842 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) fees4
      ((minus4.take 1125).map Term.w).sum 61 24576 6400 7680 86507578 12021869409010 34 1159842 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) fees4
      ((minus4.take 1125).map Term.w).sum 61 24576 7680 8960 86507578 12021869409010 34 1159842 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) fees4
      ((minus4.take 1125).map Term.w).sum 61 24576 8960 10240 86507578 12021869409010 34 1159842 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) fees4
      ((minus4.take 1125).map Term.w).sum 62 24576 10240 11520 86507578 12021869409010 34 1159842 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 1210 1125)
      (Bands.reduced minus4 plus4 1125 1210) fees4
      ((minus4.take 1125).map Term.w).sum 62 24576 11520 12800 86507578 12021869409010 34 1159842 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1210) (k:=1125) (s:=6400) (t:=7680) (u:=24576)
      (by decide) (l:=157286400) (h:=188743680) rfl rfl plus4Rate1210x minus4Rate1125x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.prune (j:=1210) (k:=1125) (s:=7680) (t:=8960) (u:=24576)
      (by decide) (l:=188743680) (h:=220200960) rfl rfl plus4Rate1210x minus4Rate1125x
      (Fast6.endpoints reduced12 band12_1)))
      (Bands.join
      (Bands.prune (j:=1210) (k:=1125) (s:=8960) (t:=10240) (u:=24576)
      (by decide) (l:=220200960) (h:=251658240) rfl rfl plus4Rate1210x minus4Rate1125x
      (Fast6.endpoints reduced12 band12_2))
      (Bands.join
      (Bands.prune (j:=1210) (k:=1125) (s:=10240) (t:=11520) (u:=24576)
      (by decide) (l:=251658240) (h:=283115520) rfl rfl plus4Rate1210x minus4Rate1125x
      (Fast6.endpoints reduced12 band12_3))
      (Bands.prune (j:=1210) (k:=1125) (s:=11520) (t:=12800) (u:=24576)
      (by decide) (l:=283115520) (h:=314572800) rfl rfl plus4Rate1210x minus4Rate1125x
      (Fast6.endpoints reduced12 band12_4)))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
