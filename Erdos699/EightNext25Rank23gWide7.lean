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

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 36864 38229 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 38229 39594 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 39594 40960 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 40960 42325 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 42325 43690 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 43690 45056 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 45056 46421 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 46421 47786 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 47786 49152 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 4718592 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36864) (t:=38229) (u:=128)
      (by decide) (l:=4718592) (h:=4893312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=0) (k:=0) (s:=38229) (t:=39594) (u:=128)
      (by decide) (l:=4893312) (h:=5068032) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39594) (t:=40960) (u:=128)
      (by decide) (l:=5068032) (h:=5242880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=0) (k:=0) (s:=40960) (t:=42325) (u:=128)
      (by decide) (l:=5242880) (h:=5417600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=42325) (t:=43690) (u:=128)
      (by decide) (l:=5417600) (h:=5592320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=0) (k:=0) (s:=43690) (t:=45056) (u:=128)
      (by decide) (l:=5592320) (h:=5767168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45056) (t:=46421) (u:=128)
      (by decide) (l:=5767168) (h:=5941888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46421) (t:=47786) (u:=128)
      (by decide) (l:=5941888) (h:=6116608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_7))
      (Bands.prune (j:=0) (k:=0) (s:=47786) (t:=49152) (u:=128)
      (by decide) (l:=6116608) (h:=6291456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_8))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 4718592 6291456 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
