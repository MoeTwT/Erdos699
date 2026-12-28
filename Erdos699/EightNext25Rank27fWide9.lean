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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 24576 25941 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 25941 27306 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 27306 28672 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 28672 30037 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 30037 31402 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 31402 32768 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 9437184 12582912 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=384)
      (by decide) (l:=9437184) (h:=9961344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=384)
      (by decide) (l:=9961344) (h:=10485504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=384)
      (by decide) (l:=10485504) (h:=11010048) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=384)
      (by decide) (l:=11010048) (h:=11534208) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=384)
      (by decide) (l:=11534208) (h:=12058368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=384)
      (by decide) (l:=12058368) (h:=12582912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_5)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 9437184 12582912 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
