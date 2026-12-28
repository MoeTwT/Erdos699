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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 917504 1376256 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=32)
      (by decide) (l:=917504) (h:=963360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=32)
      (by decide) (l:=963360) (h:=1009248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=32)
      (by decide) (l:=1009248) (h:=1055104) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=32)
      (by decide) (l:=1055104) (h:=1100992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=32)
      (by decide) (l:=1100992) (h:=1146880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=32)
      (by decide) (l:=1146880) (h:=1192736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=32)
      (by decide) (l:=1192736) (h:=1238624) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=32)
      (by decide) (l:=1238624) (h:=1284480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=32)
      (by decide) (l:=1284480) (h:=1330368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=32)
      (by decide) (l:=1330368) (h:=1376256) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 917504 1376256 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
