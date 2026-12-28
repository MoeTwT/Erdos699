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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 36864 38229 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 38229 39594 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 39594 40960 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 40960 42325 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 42325 43690 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 43690 45056 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 45056 46421 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 46421 47786 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 47786 49152 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 589824 786432 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36864) (t:=38229) (u:=16)
      (by decide) (l:=589824) (h:=611664) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=38229) (t:=39594) (u:=16)
      (by decide) (l:=611664) (h:=633504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39594) (t:=40960) (u:=16)
      (by decide) (l:=633504) (h:=655360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))
      (Bands.prune (j:=0) (k:=0) (s:=40960) (t:=42325) (u:=16)
      (by decide) (l:=655360) (h:=677200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=42325) (t:=43690) (u:=16)
      (by decide) (l:=677200) (h:=699040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=43690) (t:=45056) (u:=16)
      (by decide) (l:=699040) (h:=720896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45056) (t:=46421) (u:=16)
      (by decide) (l:=720896) (h:=742736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46421) (t:=47786) (u:=16)
      (by decide) (l:=742736) (h:=764576) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.prune (j:=0) (k:=0) (s:=47786) (t:=49152) (u:=16)
      (by decide) (l:=764576) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 589824 786432 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
