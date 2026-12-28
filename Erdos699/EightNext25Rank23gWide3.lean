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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 36864 38229 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 38229 39594 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 39594 40960 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 40960 42325 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 42325 43690 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 43690 45056 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 45056 46421 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 46421 47786 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 47786 49152 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1179648 1572864 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36864) (t:=38229) (u:=32)
      (by decide) (l:=1179648) (h:=1223328) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=38229) (t:=39594) (u:=32)
      (by decide) (l:=1223328) (h:=1267008) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39594) (t:=40960) (u:=32)
      (by decide) (l:=1267008) (h:=1310720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.prune (j:=0) (k:=0) (s:=40960) (t:=42325) (u:=32)
      (by decide) (l:=1310720) (h:=1354400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=42325) (t:=43690) (u:=32)
      (by decide) (l:=1354400) (h:=1398080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=43690) (t:=45056) (u:=32)
      (by decide) (l:=1398080) (h:=1441792) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45056) (t:=46421) (u:=32)
      (by decide) (l:=1441792) (h:=1485472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46421) (t:=47786) (u:=32)
      (by decide) (l:=1485472) (h:=1529152) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))
      (Bands.prune (j:=0) (k:=0) (s:=47786) (t:=49152) (u:=32)
      (by decide) (l:=1529152) (h:=1572864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1179648 1572864 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
