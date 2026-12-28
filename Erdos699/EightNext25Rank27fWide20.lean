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

private theorem plus4Rate1184x :
    Bands.exactRates (plus4.take 1184) = true := by
  decide +kernel

private theorem minus4Rate1101x :
    Bands.exactRates (minus4.take 1101) = true := by
  decide +kernel

private theorem reduced20 :
    Fast6.ready (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) 108911116 27354625249384 3600000 = true := by
  decide +kernel

private theorem band20_0 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 64 24576 16384 17749 108911116 27354625249384 36 3600000 = true := by
  decide +kernel

private theorem band20_1 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 65 24576 17749 19114 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band20_2 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 65 24576 19114 20480 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band20_3 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 65 24576 20480 21845 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band20_4 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 21845 23210 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band20_5 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 23210 24576 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem strip20 : Bands.Band plus4 minus4 fees4 0 402653184 603979776 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=16384) (t:=17749) (u:=24576)
      (by decide) (l:=402653184) (h:=436199424) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_0))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=17749) (t:=19114) (u:=24576)
      (by decide) (l:=436199424) (h:=469745664) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_1))
      (Bands.prune (j:=1184) (k:=1101) (s:=19114) (t:=20480) (u:=24576)
      (by decide) (l:=469745664) (h:=503316480) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_2))))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=20480) (t:=21845) (u:=24576)
      (by decide) (l:=503316480) (h:=536862720) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_3))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=21845) (t:=23210) (u:=24576)
      (by decide) (l:=536862720) (h:=570408960) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_4))
      (Bands.prune (j:=1184) (k:=1101) (s:=23210) (t:=24576) (u:=24576)
      (by decide) (l:=570408960) (h:=603979776) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced20 band20_5)))))

theorem wide20 : Bands.Band plus4 minus4 fees4 0 402653184 603979776 :=
  strip20

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
