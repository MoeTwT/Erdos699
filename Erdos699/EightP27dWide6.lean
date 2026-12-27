module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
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
      (Bands.reduced minus4 plus4 0 0) 766415224 16182497442575 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 120 10240 11702 766415224 16182497442575 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 120 11702 13165 766415224 16182497442575 34 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 120 13165 14628 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 120 14628 16091 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 120 16091 17554 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 120 17554 19017 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 120 19017 20480 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11702) (u:=120)
      (by decide) (l:=1228800) (h:=1404240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11702) (t:=13165) (u:=120)
      (by decide) (l:=1404240) (h:=1579800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=0) (k:=0) (s:=13165) (t:=14628) (u:=120)
      (by decide) (l:=1579800) (h:=1755360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=14628) (t:=16091) (u:=120)
      (by decide) (l:=1755360) (h:=1930920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=0) (k:=0) (s:=16091) (t:=17554) (u:=120)
      (by decide) (l:=1930920) (h:=2106480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17554) (t:=19017) (u:=120)
      (by decide) (l:=2106480) (h:=2282040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.prune (j:=0) (k:=0) (s:=19017) (t:=20480) (u:=120)
      (by decide) (l:=2282040) (h:=2457600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_6)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
