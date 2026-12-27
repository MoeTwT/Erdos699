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

private theorem plus4Rate209x :
    Bands.exactRates (plus4.take 209) = true := by
  decide +kernel

private theorem minus4Rate197x :
    Bands.exactRates (minus4.take 197) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 209 197)
      (Bands.reduced minus4 plus4 197 209) 558315324 28853142496223 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 209 197)
      (Bands.reduced minus4 plus4 197 209) fees4
      ((minus4.take 197).map Term.w).sum 56 3072 3200 4266 558315324 28853142496223 33 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 209 197)
      (Bands.reduced minus4 plus4 197 209) fees4
      ((minus4.take 197).map Term.w).sum 56 3072 4266 5333 558315324 28853142496223 33 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 209 197)
      (Bands.reduced minus4 plus4 197 209) fees4
      ((minus4.take 197).map Term.w).sum 57 3072 5333 6400 558315324 28853142496223 33 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.prune (j:=209) (k:=197) (s:=3200) (t:=4266) (u:=3072)
      (by decide) (l:=9830400) (h:=13105152) rfl rfl plus4Rate209x minus4Rate197x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=209) (k:=197) (s:=4266) (t:=5333) (u:=3072)
      (by decide) (l:=13105152) (h:=16382976) rfl rfl plus4Rate209x minus4Rate197x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=209) (k:=197) (s:=5333) (t:=6400) (u:=3072)
      (by decide) (l:=16382976) (h:=19660800) rfl rfl plus4Rate209x minus4Rate197x
      (Fast6.endpoints reduced6 band6_2))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
