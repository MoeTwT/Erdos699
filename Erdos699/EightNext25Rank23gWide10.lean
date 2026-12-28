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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 24576 25941 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 25941 27306 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 27306 28672 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 28672 30037 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 30037 31402 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 31402 32768 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 32768 34133 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 34133 35498 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 35498 36864 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 12582912 18874368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=512)
      (by decide) (l:=12582912) (h:=13281792) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=512)
      (by decide) (l:=13281792) (h:=13980672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=512)
      (by decide) (l:=13980672) (h:=14680064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=512)
      (by decide) (l:=14680064) (h:=15378944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=512)
      (by decide) (l:=15378944) (h:=16077824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=512)
      (by decide) (l:=16077824) (h:=16777216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32768) (t:=34133) (u:=512)
      (by decide) (l:=16777216) (h:=17476096) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=34133) (t:=35498) (u:=512)
      (by decide) (l:=17476096) (h:=18174976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.prune (j:=0) (k:=0) (s:=35498) (t:=36864) (u:=512)
      (by decide) (l:=18174976) (h:=18874368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_8))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 12582912 18874368 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
