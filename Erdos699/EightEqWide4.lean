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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2266189922 17763564664497 162027 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 40 10240 11702 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 40 11702 13165 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 40 13165 14628 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 40 14628 16091 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 40 16091 17554 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 40 17554 19017 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 40 19017 20480 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 409600 819200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11702) (u:=40)
      (by decide) (l:=409600) (h:=468080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11702) (t:=13165) (u:=40)
      (by decide) (l:=468080) (h:=526600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=13165) (t:=14628) (u:=40)
      (by decide) (l:=526600) (h:=585120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=14628) (t:=16091) (u:=40)
      (by decide) (l:=585120) (h:=643640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=16091) (t:=17554) (u:=40)
      (by decide) (l:=643640) (h:=702160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17554) (t:=19017) (u:=40)
      (by decide) (l:=702160) (h:=760680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.prune (j:=0) (k:=0) (s:=19017) (t:=20480) (u:=40)
      (by decide) (l:=760680) (h:=819200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6)))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 409600 819200 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
