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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 16 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band0_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 458752 688128 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=16)
      (by decide) (l:=458752) (h:=481680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=16)
      (by decide) (l:=481680) (h:=504624) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=16)
      (by decide) (l:=504624) (h:=527552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=16)
      (by decide) (l:=527552) (h:=550496) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=16)
      (by decide) (l:=550496) (h:=573440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=16)
      (by decide) (l:=573440) (h:=596368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=16)
      (by decide) (l:=596368) (h:=619312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=16)
      (by decide) (l:=619312) (h:=642240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=16)
      (by decide) (l:=642240) (h:=665184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=16)
      (by decide) (l:=665184) (h:=688128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_9))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 458752 688128 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
