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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2266189922 17763564664497 162027 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 10 10240 11702 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 10 11702 13165 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 10 13165 14628 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 10 14628 16091 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 10 16091 17554 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 10 17554 19017 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 10 19017 20480 2266189922 17763564664497 32 162027 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 102400 204800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11702) (u:=10)
      (by decide) (l:=102400) (h:=117020) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11702) (t:=13165) (u:=10)
      (by decide) (l:=117020) (h:=131650) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=13165) (t:=14628) (u:=10)
      (by decide) (l:=131650) (h:=146280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=14628) (t:=16091) (u:=10)
      (by decide) (l:=146280) (h:=160910) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=16091) (t:=17554) (u:=10)
      (by decide) (l:=160910) (h:=175540) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17554) (t:=19017) (u:=10)
      (by decide) (l:=175540) (h:=190170) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5))
      (Bands.prune (j:=0) (k:=0) (s:=19017) (t:=20480) (u:=10)
      (by decide) (l:=190170) (h:=204800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6)))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 102400 204800 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
