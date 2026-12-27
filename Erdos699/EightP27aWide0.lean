module

public import Erdos699.EightP27aWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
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
      (Bands.reduced minus4 plus4 0 0) 1182003615 23643449483831 1176000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 10 10240 11702 1182003615 23643449483831 34 1176000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 10 11702 13165 1182003615 23643449483831 34 1176000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 10 13165 14628 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 10 14628 16091 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 10 16091 17554 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 10 17554 19017 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 10 19017 20480 1182003615 23643449483831 35 1176000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 102400 204800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11702) (u:=10)
      (by decide) (l:=102400) (h:=117020) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11702) (t:=13165) (u:=10)
      (by decide) (l:=117020) (h:=131650) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1))
      (Bands.prune (j:=0) (k:=0) (s:=13165) (t:=14628) (u:=10)
      (by decide) (l:=131650) (h:=146280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=14628) (t:=16091) (u:=10)
      (by decide) (l:=146280) (h:=160910) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.prune (j:=0) (k:=0) (s:=16091) (t:=17554) (u:=10)
      (by decide) (l:=160910) (h:=175540) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17554) (t:=19017) (u:=10)
      (by decide) (l:=175540) (h:=190170) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5))
      (Bands.prune (j:=0) (k:=0) (s:=19017) (t:=20480) (u:=10)
      (by decide) (l:=190170) (h:=204800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6)))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 102400 204800 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
