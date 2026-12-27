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

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 240 10240 11702 737173638 14337424851556 34 1159842 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 240 11702 13165 737173638 14337424851556 34 1159842 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 240 13165 14628 737173638 14337424851556 34 1159842 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 240 14628 16091 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 240 16091 17554 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 240 17554 19017 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 240 19017 20480 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11702) (u:=240)
      (by decide) (l:=2457600) (h:=2808480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11702) (t:=13165) (u:=240)
      (by decide) (l:=2808480) (h:=3159600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=0) (k:=0) (s:=13165) (t:=14628) (u:=240)
      (by decide) (l:=3159600) (h:=3510720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=14628) (t:=16091) (u:=240)
      (by decide) (l:=3510720) (h:=3861840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=0) (k:=0) (s:=16091) (t:=17554) (u:=240)
      (by decide) (l:=3861840) (h:=4212960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17554) (t:=19017) (u:=240)
      (by decide) (l:=4212960) (h:=4564080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.prune (j:=0) (k:=0) (s:=19017) (t:=20480) (u:=240)
      (by decide) (l:=4564080) (h:=4915200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_6)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
