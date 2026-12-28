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

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 24576 25941 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 25941 27306 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 27306 28672 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 28672 30037 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 30037 31402 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 31402 32768 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 32768 34133 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 34133 35498 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 35498 36864 691896248 32438249546901 37 3600000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 3145728 4718592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=128)
      (by decide) (l:=3145728) (h:=3320448) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=128)
      (by decide) (l:=3320448) (h:=3495168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=128)
      (by decide) (l:=3495168) (h:=3670016) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=128)
      (by decide) (l:=3670016) (h:=3844736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=128)
      (by decide) (l:=3844736) (h:=4019456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=128)
      (by decide) (l:=4019456) (h:=4194304) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32768) (t:=34133) (u:=128)
      (by decide) (l:=4194304) (h:=4369024) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=34133) (t:=35498) (u:=128)
      (by decide) (l:=4369024) (h:=4543744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=0) (k:=0) (s:=35498) (t:=36864) (u:=128)
      (by decide) (l:=4543744) (h:=4718592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 3145728 4718592 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
