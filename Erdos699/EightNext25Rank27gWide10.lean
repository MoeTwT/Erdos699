module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1150x :
    Bands.exactRates (plus4.take 1150) = true := by
  decide +kernel

private theorem minus4Rate1082x :
    Bands.exactRates (minus4.take 1082) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) 90585184 19996825209589 2560000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 12288 13653 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 13653 15018 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 15018 16384 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 16384 17749 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 17749 19114 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 19114 20480 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 64 24576 20480 21845 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 65 24576 21845 23210 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 1150 1082)
      (Bands.reduced minus4 plus4 1082 1150) fees4
      ((minus4.take 1082).map Term.w).sum 65 24576 23210 24576 90585184 19996825209589 36 2560000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1150) (k:=1082) (s:=12288) (t:=13653) (u:=24576)
      (by decide) (l:=301989888) (h:=335536128) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=1150) (k:=1082) (s:=13653) (t:=15018) (u:=24576)
      (by decide) (l:=335536128) (h:=369082368) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=1150) (k:=1082) (s:=15018) (t:=16384) (u:=24576)
      (by decide) (l:=369082368) (h:=402653184) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=1150) (k:=1082) (s:=16384) (t:=17749) (u:=24576)
      (by decide) (l:=402653184) (h:=436199424) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1150) (k:=1082) (s:=17749) (t:=19114) (u:=24576)
      (by decide) (l:=436199424) (h:=469745664) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=1150) (k:=1082) (s:=19114) (t:=20480) (u:=24576)
      (by decide) (l:=469745664) (h:=503316480) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_5)))
      (Bands.join
      (Bands.prune (j:=1150) (k:=1082) (s:=20480) (t:=21845) (u:=24576)
      (by decide) (l:=503316480) (h:=536862720) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.join
      (Bands.prune (j:=1150) (k:=1082) (s:=21845) (t:=23210) (u:=24576)
      (by decide) (l:=536862720) (h:=570408960) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.prune (j:=1150) (k:=1082) (s:=23210) (t:=24576) (u:=24576)
      (by decide) (l:=570408960) (h:=603979776) rfl rfl plus4Rate1150x minus4Rate1082x
      (Fast6.endpoints reduced10 band10_8))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
