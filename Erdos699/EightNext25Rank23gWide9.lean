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

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 36864 38229 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 38229 39594 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 39594 40960 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 40960 42325 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 42325 43690 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 43690 45056 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 45056 46421 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 46421 47786 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 47786 49152 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 9437184 12582912 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36864) (t:=38229) (u:=256)
      (by decide) (l:=9437184) (h:=9786624) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=0) (k:=0) (s:=38229) (t:=39594) (u:=256)
      (by decide) (l:=9786624) (h:=10136064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39594) (t:=40960) (u:=256)
      (by decide) (l:=10136064) (h:=10485760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=0) (k:=0) (s:=40960) (t:=42325) (u:=256)
      (by decide) (l:=10485760) (h:=10835200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=42325) (t:=43690) (u:=256)
      (by decide) (l:=10835200) (h:=11184640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=0) (k:=0) (s:=43690) (t:=45056) (u:=256)
      (by decide) (l:=11184640) (h:=11534336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45056) (t:=46421) (u:=256)
      (by decide) (l:=11534336) (h:=11883776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46421) (t:=47786) (u:=256)
      (by decide) (l:=11883776) (h:=12233216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=0) (k:=0) (s:=47786) (t:=49152) (u:=256)
      (by decide) (l:=12233216) (h:=12582912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 9437184 12582912 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
