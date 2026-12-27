module

public import Erdos699.EightP23fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1142519080 21020995971579 1176000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 22400 23466 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 23466 24533 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 24533 25600 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 268800 307200 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22400) (t:=23466) (u:=12)
      (by decide) (l:=268800) (h:=281592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23466) (t:=24533) (u:=12)
      (by decide) (l:=281592) (h:=294396) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1))
      (Bands.prune (j:=0) (k:=0) (s:=24533) (t:=25600) (u:=12)
      (by decide) (l:=294396) (h:=307200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 268800 307200 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
