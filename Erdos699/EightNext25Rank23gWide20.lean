module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1268x :
    Bands.exactRates (plus4.take 1268) = true := by
  decide +kernel

private theorem minus4Rate1148x :
    Bands.exactRates (minus4.take 1148) = true := by
  decide +kernel

private theorem reduced20 :
    Fast6.ready (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) 135591290 30421467598432 3600000 = true := by
  decide +kernel

private theorem band20_0 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 65 16384 24576 25941 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_1 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 65 16384 25941 27306 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_2 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 65 16384 27306 28672 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_3 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 65 16384 28672 30037 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_4 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 65 16384 30037 31402 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_5 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 66 16384 31402 32768 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_6 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 66 16384 32768 34133 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_7 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 66 16384 34133 35498 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem band20_8 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 66 16384 35498 36864 135591290 30421467598432 37 3600000 = true := by
  decide +kernel

private theorem strip20 : Bands.Band plus4 minus4 fees4 0 402653184 603979776 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=24576) (t:=25941) (u:=16384)
      (by decide) (l:=402653184) (h:=425017344) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_0))
      (Bands.prune (j:=1268) (k:=1148) (s:=25941) (t:=27306) (u:=16384)
      (by decide) (l:=425017344) (h:=447381504) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_1)))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=27306) (t:=28672) (u:=16384)
      (by decide) (l:=447381504) (h:=469762048) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_2))
      (Bands.prune (j:=1268) (k:=1148) (s:=28672) (t:=30037) (u:=16384)
      (by decide) (l:=469762048) (h:=492126208) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=30037) (t:=31402) (u:=16384)
      (by decide) (l:=492126208) (h:=514490368) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_4))
      (Bands.prune (j:=1268) (k:=1148) (s:=31402) (t:=32768) (u:=16384)
      (by decide) (l:=514490368) (h:=536870912) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_5)))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=32768) (t:=34133) (u:=16384)
      (by decide) (l:=536870912) (h:=559235072) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_6))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=34133) (t:=35498) (u:=16384)
      (by decide) (l:=559235072) (h:=581599232) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_7))
      (Bands.prune (j:=1268) (k:=1148) (s:=35498) (t:=36864) (u:=16384)
      (by decide) (l:=581599232) (h:=603979776) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced20 band20_8))))))

theorem wide20 : Bands.Band plus4 minus4 fees4 0 402653184 603979776 :=
  strip20

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
