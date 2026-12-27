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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2266189922 17763564664497 162027 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 128 6400 7680 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 128 7680 8960 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 128 8960 10240 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 128 10240 11520 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 128 11520 12800 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 819200 1638400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6400) (t:=7680) (u:=128)
      (by decide) (l:=819200) (h:=983040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=7680) (t:=8960) (u:=128)
      (by decide) (l:=983040) (h:=1146880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=128)
      (by decide) (l:=1146880) (h:=1310720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11520) (u:=128)
      (by decide) (l:=1310720) (h:=1474560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12800) (u:=128)
      (by decide) (l:=1474560) (h:=1638400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 819200 1638400 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
