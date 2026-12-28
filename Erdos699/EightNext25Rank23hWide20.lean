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

private theorem plus4Rate1133x :
    Bands.exactRates (plus4.take 1133) = true := by
  decide +kernel

private theorem minus4Rate975x :
    Bands.exactRates (minus4.take 975) = true := by
  decide +kernel

private theorem reduced20 :
    Fast6.ready (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) 157200734 34728218158439 3586198 = true := by
  decide +kernel

private theorem band20_0 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 65 16384 28672 30105 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_1 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 65 16384 30105 31539 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_2 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 66 16384 31539 32972 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_3 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 66 16384 32972 34406 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_4 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 66 16384 34406 35840 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_5 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 66 16384 35840 37273 157200734 34728218158439 37 3586198 = true := by
  decide +kernel

private theorem band20_6 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 37273 38707 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band20_7 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 38707 40140 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band20_8 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 40140 41574 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band20_9 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 41574 43008 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem strip20 : Bands.Band plus4 minus4 fees4 0 469762048 704643072 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=28672) (t:=30105) (u:=16384)
      (by decide) (l:=469762048) (h:=493240320) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_0))
      (Bands.prune (j:=1133) (k:=975) (s:=30105) (t:=31539) (u:=16384)
      (by decide) (l:=493240320) (h:=516734976) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_1)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=31539) (t:=32972) (u:=16384)
      (by decide) (l:=516734976) (h:=540213248) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_2))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=32972) (t:=34406) (u:=16384)
      (by decide) (l:=540213248) (h:=563707904) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_3))
      (Bands.prune (j:=1133) (k:=975) (s:=34406) (t:=35840) (u:=16384)
      (by decide) (l:=563707904) (h:=587202560) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=35840) (t:=37273) (u:=16384)
      (by decide) (l:=587202560) (h:=610680832) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_5))
      (Bands.prune (j:=1133) (k:=975) (s:=37273) (t:=38707) (u:=16384)
      (by decide) (l:=610680832) (h:=634175488) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_6)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=38707) (t:=40140) (u:=16384)
      (by decide) (l:=634175488) (h:=657653760) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_7))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=40140) (t:=41574) (u:=16384)
      (by decide) (l:=657653760) (h:=681148416) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_8))
      (Bands.prune (j:=1133) (k:=975) (s:=41574) (t:=43008) (u:=16384)
      (by decide) (l:=681148416) (h:=704643072) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced20 band20_9))))))

theorem wide20 : Bands.Band plus4 minus4 fees4 0 469762048 704643072 :=
  strip20

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
