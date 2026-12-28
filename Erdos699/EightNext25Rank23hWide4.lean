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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1835008 2752512 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=64)
      (by decide) (l:=1835008) (h:=1926720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=64)
      (by decide) (l:=1926720) (h:=2018496) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=64)
      (by decide) (l:=2018496) (h:=2110208) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=64)
      (by decide) (l:=2110208) (h:=2201984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=64)
      (by decide) (l:=2201984) (h:=2293760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=64)
      (by decide) (l:=2293760) (h:=2385472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=64)
      (by decide) (l:=2385472) (h:=2477248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=64)
      (by decide) (l:=2477248) (h:=2568960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=64)
      (by decide) (l:=2568960) (h:=2660736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=64)
      (by decide) (l:=2660736) (h:=2752512) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1835008 2752512 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
