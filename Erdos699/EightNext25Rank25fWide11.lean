module

public import Erdos699.EightNext25Rank25fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1198x :
    Bands.exactRates (plus4.take 1198) = true := by
  decide +kernel

private theorem minus4Rate1101x :
    Bands.exactRates (minus4.take 1101) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) 213241018 26088131680152 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 62 24576 12288 13653 213241018 26088131680152 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 13653 15018 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 15018 16384 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 16384 17749 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 17749 19114 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 19114 20480 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 63 24576 20480 21845 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 64 24576 21845 23210 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1198 1101)
      (Bands.reduced minus4 plus4 1101 1198) fees4
      ((minus4.take 1101).map Term.w).sum 64 24576 23210 24576 213241018 26088131680152 35 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1198) (k:=1101) (s:=12288) (t:=13653) (u:=24576)
      (by decide) (l:=301989888) (h:=335536128) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1198) (k:=1101) (s:=13653) (t:=15018) (u:=24576)
      (by decide) (l:=335536128) (h:=369082368) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1198) (k:=1101) (s:=15018) (t:=16384) (u:=24576)
      (by decide) (l:=369082368) (h:=402653184) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.prune (j:=1198) (k:=1101) (s:=16384) (t:=17749) (u:=24576)
      (by decide) (l:=402653184) (h:=436199424) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1198) (k:=1101) (s:=17749) (t:=19114) (u:=24576)
      (by decide) (l:=436199424) (h:=469745664) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=1198) (k:=1101) (s:=19114) (t:=20480) (u:=24576)
      (by decide) (l:=469745664) (h:=503316480) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_5)))
      (Bands.join
      (Bands.prune (j:=1198) (k:=1101) (s:=20480) (t:=21845) (u:=24576)
      (by decide) (l:=503316480) (h:=536862720) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.join
      (Bands.prune (j:=1198) (k:=1101) (s:=21845) (t:=23210) (u:=24576)
      (by decide) (l:=536862720) (h:=570408960) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_7))
      (Bands.prune (j:=1198) (k:=1101) (s:=23210) (t:=24576) (u:=24576)
      (by decide) (l:=570408960) (h:=603979776) rfl rfl plus4Rate1198x minus4Rate1101x
      (Fast6.endpoints reduced11 band11_8))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
