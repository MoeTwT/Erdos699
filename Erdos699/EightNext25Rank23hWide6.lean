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

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band6_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 3670016 5505024 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=128)
      (by decide) (l:=3670016) (h:=3853440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=128)
      (by decide) (l:=3853440) (h:=4036992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=128)
      (by decide) (l:=4036992) (h:=4220416) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=128)
      (by decide) (l:=4220416) (h:=4403968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=128)
      (by decide) (l:=4403968) (h:=4587520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=128)
      (by decide) (l:=4587520) (h:=4770944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=128)
      (by decide) (l:=4770944) (h:=4954496) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=128)
      (by decide) (l:=4954496) (h:=5137920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=128)
      (by decide) (l:=5137920) (h:=5321472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=128)
      (by decide) (l:=5321472) (h:=5505024) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_9))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 3670016 5505024 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
