module

public import Erdos699.EightNext25Rank25cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate945x :
    Bands.exactRates (plus4.take 945) = true := by
  decide +kernel

private theorem minus4Rate898x :
    Bands.exactRates (minus4.take 898) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) 256786037 26643318501537 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) fees4
      ((minus4.take 898).map Term.w).sum 60 16384 6144 7372 256786037 26643318501537 34 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) fees4
      ((minus4.take 898).map Term.w).sum 61 16384 7372 8601 256786037 26643318501537 34 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) fees4
      ((minus4.take 898).map Term.w).sum 61 16384 8601 9830 256786037 26643318501537 34 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) fees4
      ((minus4.take 898).map Term.w).sum 61 16384 9830 11059 256786037 26643318501537 34 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 945 898)
      (Bands.reduced minus4 plus4 898 945) fees4
      ((minus4.take 898).map Term.w).sum 61 16384 11059 12288 256786037 26643318501537 34 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=945) (k:=898) (s:=6144) (t:=7372) (u:=16384)
      (by decide) (l:=100663296) (h:=120782848) rfl rfl plus4Rate945x minus4Rate898x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=945) (k:=898) (s:=7372) (t:=8601) (u:=16384)
      (by decide) (l:=120782848) (h:=140918784) rfl rfl plus4Rate945x minus4Rate898x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=945) (k:=898) (s:=8601) (t:=9830) (u:=16384)
      (by decide) (l:=140918784) (h:=161054720) rfl rfl plus4Rate945x minus4Rate898x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.join
      (Bands.prune (j:=945) (k:=898) (s:=9830) (t:=11059) (u:=16384)
      (by decide) (l:=161054720) (h:=181190656) rfl rfl plus4Rate945x minus4Rate898x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=945) (k:=898) (s:=11059) (t:=12288) (u:=16384)
      (by decide) (l:=181190656) (h:=201326592) rfl rfl plus4Rate945x minus4Rate898x
      (Fast6.endpoints reduced10 band10_4)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
