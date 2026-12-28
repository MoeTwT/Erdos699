module

public import Erdos699.EightNext25Rank25eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate299x :
    Bands.exactRates (plus4.take 299) = true := by
  decide +kernel

private theorem minus4Rate321x :
    Bands.exactRates (minus4.take 321) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 299 321)
      (Bands.reduced minus4 plus4 321 299) 750783350 11784483075403 145600 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 299 321)
      (Bands.reduced minus4 plus4 321 299) fees4
      ((minus4.take 321).map Term.w).sum 54 4096 3072 4096 750783350 11784483075403 30 145600 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 299 321)
      (Bands.reduced minus4 plus4 321 299) fees4
      ((minus4.take 321).map Term.w).sum 54 4096 4096 5120 750783350 11784483075403 30 145600 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 299 321)
      (Bands.reduced minus4 plus4 321 299) fees4
      ((minus4.take 321).map Term.w).sum 54 4096 5120 6144 750783350 11784483075403 30 145600 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  (Bands.join
      (Bands.prune (j:=299) (k:=321) (s:=3072) (t:=4096) (u:=4096)
      (by decide) (l:=12582912) (h:=16777216) rfl rfl plus4Rate299x minus4Rate321x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=299) (k:=321) (s:=4096) (t:=5120) (u:=4096)
      (by decide) (l:=16777216) (h:=20971520) rfl rfl plus4Rate299x minus4Rate321x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=299) (k:=321) (s:=5120) (t:=6144) (u:=4096)
      (by decide) (l:=20971520) (h:=25165824) rfl rfl plus4Rate299x minus4Rate321x
      (Fast6.endpoints reduced9 band9_2))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
