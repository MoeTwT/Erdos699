module

public import Erdos699.EightP23bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate811x :
    Bands.exactRates (plus4.take 811) = true := by
  decide +kernel

private theorem minus4Rate795x :
    Bands.exactRates (minus4.take 795) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 811 795)
      (Bands.reduced minus4 plus4 795 811) 244312557 26495349543272 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 811 795)
      (Bands.reduced minus4 plus4 795 811) fees4
      ((minus4.take 795).map Term.w).sum 59 16384 4800 6000 244312557 26495349543272 33 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 811 795)
      (Bands.reduced minus4 plus4 795 811) fees4
      ((minus4.take 795).map Term.w).sum 59 16384 6000 7200 244312557 26495349543272 33 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 811 795)
      (Bands.reduced minus4 plus4 795 811) fees4
      ((minus4.take 795).map Term.w).sum 61 16384 7200 8400 244312557 26495349543272 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 811 795)
      (Bands.reduced minus4 plus4 795 811) fees4
      ((minus4.take 795).map Term.w).sum 61 16384 8400 9600 244312557 26495349543272 34 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=811) (k:=795) (s:=4800) (t:=6000) (u:=16384)
      (by decide) (l:=78643200) (h:=98304000) rfl rfl plus4Rate811x minus4Rate795x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=811) (k:=795) (s:=6000) (t:=7200) (u:=16384)
      (by decide) (l:=98304000) (h:=117964800) rfl rfl plus4Rate811x minus4Rate795x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=811) (k:=795) (s:=7200) (t:=8400) (u:=16384)
      (by decide) (l:=117964800) (h:=137625600) rfl rfl plus4Rate811x minus4Rate795x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=811) (k:=795) (s:=8400) (t:=9600) (u:=16384)
      (by decide) (l:=137625600) (h:=157286400) rfl rfl plus4Rate811x minus4Rate795x
      (Fast6.endpoints reduced9 band9_3))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
