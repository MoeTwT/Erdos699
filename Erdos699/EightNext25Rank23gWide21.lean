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

private theorem plus4Rate1268x :
    Bands.exactRates (plus4.take 1268) = true := by
  decide +kernel

private theorem minus4Rate1148x :
    Bands.exactRates (minus4.take 1148) = true := by
  decide +kernel

private theorem reduced21 :
    Fast6.ready (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) 135591290 30421467598432 3600000 = true := by
  decide +kernel

private theorem band21_0 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 36864 38229 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_1 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 38229 39594 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_2 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 39594 40960 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_3 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 40960 42325 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_4 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 42325 43690 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_5 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 43690 45056 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_6 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 45056 46421 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_7 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 46421 47786 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem band21_8 :
    Fast6.band (Bands.reduced plus4 minus4 1268 1148)
      (Bands.reduced minus4 plus4 1148 1268) fees4
      ((minus4.take 1148).map Term.w).sum 67 16384 47786 49152 135591290 30421467598432 38 3600000 = true := by
  decide +kernel

private theorem strip21 : Bands.Band plus4 minus4 fees4 0 603979776 805306368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=36864) (t:=38229) (u:=16384)
      (by decide) (l:=603979776) (h:=626343936) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_0))
      (Bands.prune (j:=1268) (k:=1148) (s:=38229) (t:=39594) (u:=16384)
      (by decide) (l:=626343936) (h:=648708096) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_1)))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=39594) (t:=40960) (u:=16384)
      (by decide) (l:=648708096) (h:=671088640) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_2))
      (Bands.prune (j:=1268) (k:=1148) (s:=40960) (t:=42325) (u:=16384)
      (by decide) (l:=671088640) (h:=693452800) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=42325) (t:=43690) (u:=16384)
      (by decide) (l:=693452800) (h:=715816960) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_4))
      (Bands.prune (j:=1268) (k:=1148) (s:=43690) (t:=45056) (u:=16384)
      (by decide) (l:=715816960) (h:=738197504) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_5)))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=45056) (t:=46421) (u:=16384)
      (by decide) (l:=738197504) (h:=760561664) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_6))
      (Bands.join
      (Bands.prune (j:=1268) (k:=1148) (s:=46421) (t:=47786) (u:=16384)
      (by decide) (l:=760561664) (h:=782925824) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_7))
      (Bands.prune (j:=1268) (k:=1148) (s:=47786) (t:=49152) (u:=16384)
      (by decide) (l:=782925824) (h:=805306368) rfl rfl plus4Rate1268x minus4Rate1148x
      (Fast6.endpoints reduced21 band21_8))))))

theorem wide21 : Bands.Band plus4 minus4 fees4 0 603979776 805306368 :=
  strip21

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
