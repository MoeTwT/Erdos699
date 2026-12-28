module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate222x :
    Bands.exactRates (plus4.take 222) = true := by
  decide +kernel

private theorem minus4Rate323x :
    Bands.exactRates (minus4.take 323) = true := by
  decide +kernel

private theorem reduced14 :
    Fast6.ready (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) 304366150 29116053623153 3600000 = true := by
  decide +kernel

private theorem band14_0 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 61 3072 16384 17749 304366150 29116053623153 36 3600000 = true := by
  decide +kernel

private theorem band14_1 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 62 3072 17749 19114 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band14_2 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 62 3072 19114 20480 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band14_3 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 62 3072 20480 21845 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band14_4 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 21845 23210 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem band14_5 :
    Fast6.band (Bands.reduced plus4 minus4 222 323)
      (Bands.reduced minus4 plus4 323 222) fees4
      ((minus4.take 323).map Term.w).sum 63 3072 23210 24576 304366150 29116053623153 37 3600000 = true := by
  decide +kernel

private theorem strip14 : Bands.Band plus4 minus4 fees4 0 50331648 75497472 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=16384) (t:=17749) (u:=3072)
      (by decide) (l:=50331648) (h:=54524928) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_0))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=17749) (t:=19114) (u:=3072)
      (by decide) (l:=54524928) (h:=58718208) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_1))
      (Bands.prune (j:=222) (k:=323) (s:=19114) (t:=20480) (u:=3072)
      (by decide) (l:=58718208) (h:=62914560) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_2))))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=20480) (t:=21845) (u:=3072)
      (by decide) (l:=62914560) (h:=67107840) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_3))
      (Bands.join
      (Bands.prune (j:=222) (k:=323) (s:=21845) (t:=23210) (u:=3072)
      (by decide) (l:=67107840) (h:=71301120) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_4))
      (Bands.prune (j:=222) (k:=323) (s:=23210) (t:=24576) (u:=3072)
      (by decide) (l:=71301120) (h:=75497472) rfl rfl plus4Rate222x minus4Rate323x
      (Fast6.endpoints reduced14 band14_5)))))

theorem wide14 : Bands.Band plus4 minus4 fees4 0 50331648 75497472 :=
  strip14

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
