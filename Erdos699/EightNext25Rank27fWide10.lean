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

private theorem plus4Rate23x :
    Bands.exactRates (plus4.take 23) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) 550954432 29379730672488 3600000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 59 768 16384 17749 550954432 29379730672488 36 3600000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 60 768 17749 19114 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 60 768 19114 20480 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 60 768 20480 21845 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 21845 23210 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 23210 24576 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 12582912 18874368 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=16384) (t:=17749) (u:=768)
      (by decide) (l:=12582912) (h:=13631232) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=17749) (t:=19114) (u:=768)
      (by decide) (l:=13631232) (h:=14679552) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=23) (k:=0) (s:=19114) (t:=20480) (u:=768)
      (by decide) (l:=14679552) (h:=15728640) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=20480) (t:=21845) (u:=768)
      (by decide) (l:=15728640) (h:=16776960) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=21845) (t:=23210) (u:=768)
      (by decide) (l:=16776960) (h:=17825280) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=23) (k:=0) (s:=23210) (t:=24576) (u:=768)
      (by decide) (l:=17825280) (h:=18874368) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced10 band10_5)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 12582912 18874368 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
