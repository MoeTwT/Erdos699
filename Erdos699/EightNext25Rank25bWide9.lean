module

public import Erdos699.EightNext25Rank25bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate362x :
    Bands.exactRates (plus4.take 362) = true := by
  decide +kernel

private theorem minus4Rate398x :
    Bands.exactRates (minus4.take 398) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) 603766136 42804721332549 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) fees4
      ((minus4.take 398).map Term.w).sum 59 8192 6144 7372 603766136 42804721332549 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) fees4
      ((minus4.take 398).map Term.w).sum 60 8192 7372 8601 603766136 42804721332549 34 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) fees4
      ((minus4.take 398).map Term.w).sum 60 8192 8601 9830 603766136 42804721332549 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) fees4
      ((minus4.take 398).map Term.w).sum 60 8192 9830 11059 603766136 42804721332549 34 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 362 398)
      (Bands.reduced minus4 plus4 398 362) fees4
      ((minus4.take 398).map Term.w).sum 60 8192 11059 12288 603766136 42804721332549 34 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=362) (k:=398) (s:=6144) (t:=7372) (u:=8192)
      (by decide) (l:=50331648) (h:=60391424) rfl rfl plus4Rate362x minus4Rate398x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=362) (k:=398) (s:=7372) (t:=8601) (u:=8192)
      (by decide) (l:=60391424) (h:=70459392) rfl rfl plus4Rate362x minus4Rate398x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=362) (k:=398) (s:=8601) (t:=9830) (u:=8192)
      (by decide) (l:=70459392) (h:=80527360) rfl rfl plus4Rate362x minus4Rate398x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=362) (k:=398) (s:=9830) (t:=11059) (u:=8192)
      (by decide) (l:=80527360) (h:=90595328) rfl rfl plus4Rate362x minus4Rate398x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=362) (k:=398) (s:=11059) (t:=12288) (u:=8192)
      (by decide) (l:=90595328) (h:=100663296) rfl rfl plus4Rate362x minus4Rate398x
      (Fast6.endpoints reduced9 band9_4)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
