module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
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

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 7340032 11010048 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=256)
      (by decide) (l:=7340032) (h:=7706880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=256)
      (by decide) (l:=7706880) (h:=8073984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=256)
      (by decide) (l:=8073984) (h:=8440832) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=256)
      (by decide) (l:=8440832) (h:=8807936) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=256)
      (by decide) (l:=8807936) (h:=9175040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=256)
      (by decide) (l:=9175040) (h:=9541888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=256)
      (by decide) (l:=9541888) (h:=9908992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=256)
      (by decide) (l:=9908992) (h:=10275840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=256)
      (by decide) (l:=10275840) (h:=10642944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=256)
      (by decide) (l:=10642944) (h:=11010048) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_9))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 7340032 11010048 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
