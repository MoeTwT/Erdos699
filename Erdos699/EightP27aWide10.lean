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

private theorem plus4Rate1410x :
    Bands.exactRates (plus4.take 1410) = true := by
  decide +kernel

private theorem minus4Rate1213x :
    Bands.exactRates (minus4.take 1213) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1410 1213)
      (Bands.reduced minus4 plus4 1213 1410) 151308513 19913455220736 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1410 1213)
      (Bands.reduced minus4 plus4 1213 1410) fees4
      ((minus4.take 1213).map Term.w).sum 59 20480 5120 6400 151308513 19913455220736 33 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1410 1213)
      (Bands.reduced minus4 plus4 1213 1410) fees4
      ((minus4.take 1213).map Term.w).sum 61 20480 6400 7680 151308513 19913455220736 34 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1410 1213)
      (Bands.reduced minus4 plus4 1213 1410) fees4
      ((minus4.take 1213).map Term.w).sum 61 20480 7680 8960 151308513 19913455220736 34 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1410 1213)
      (Bands.reduced minus4 plus4 1213 1410) fees4
      ((minus4.take 1213).map Term.w).sum 61 20480 8960 10240 151308513 19913455220736 34 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 104857600 209715200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1410) (k:=1213) (s:=5120) (t:=6400) (u:=20480)
      (by decide) (l:=104857600) (h:=131072000) rfl rfl plus4Rate1410x minus4Rate1213x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=1410) (k:=1213) (s:=6400) (t:=7680) (u:=20480)
      (by decide) (l:=131072000) (h:=157286400) rfl rfl plus4Rate1410x minus4Rate1213x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=1410) (k:=1213) (s:=7680) (t:=8960) (u:=20480)
      (by decide) (l:=157286400) (h:=183500800) rfl rfl plus4Rate1410x minus4Rate1213x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=1410) (k:=1213) (s:=8960) (t:=10240) (u:=20480)
      (by decide) (l:=183500800) (h:=209715200) rfl rfl plus4Rate1410x minus4Rate1213x
      (Fast6.endpoints reduced10 band10_3))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 104857600 209715200 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
