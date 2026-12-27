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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 19200 20266 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 20266 21333 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 21333 22400 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 230400 268800 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20266) (u:=12)
      (by decide) (l:=230400) (h:=243192) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20266) (t:=21333) (u:=12)
      (by decide) (l:=243192) (h:=255996) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1))
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22400) (u:=12)
      (by decide) (l:=255996) (h:=268800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 230400 268800 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
