module

public import Erdos699.EightEqWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2266189922 17763564664497 162027 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 4 19200 20266 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 4 20266 21333 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 4 21333 22400 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 76800 89600 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20266) (u:=4)
      (by decide) (l:=76800) (h:=81064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20266) (t:=21333) (u:=4)
      (by decide) (l:=81064) (h:=85332) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1))
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22400) (u:=4)
      (by decide) (l:=85332) (h:=89600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 76800 89600 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
