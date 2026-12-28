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

private theorem plus4Rate22x :
    Bands.exactRates (plus4.take 22) = true := by
  decide +kernel

private theorem minus4Rate49x :
    Bands.exactRates (minus4.take 49) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) 608277053 36817150029620 3586198 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 61 1024 28672 30105 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 61 1024 30105 31539 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 62 1024 31539 32972 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 62 1024 32972 34406 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 62 1024 34406 35840 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_5 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 62 1024 35840 37273 608277053 36817150029620 37 3586198 = true := by
  decide +kernel

private theorem band12_6 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 37273 38707 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band12_7 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 38707 40140 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band12_8 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 40140 41574 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band12_9 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 41574 43008 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 29360128 44040192 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=28672) (t:=30105) (u:=1024)
      (by decide) (l:=29360128) (h:=30827520) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.prune (j:=22) (k:=49) (s:=30105) (t:=31539) (u:=1024)
      (by decide) (l:=30827520) (h:=32295936) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_1)))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=31539) (t:=32972) (u:=1024)
      (by decide) (l:=32295936) (h:=33763328) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_2))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=32972) (t:=34406) (u:=1024)
      (by decide) (l:=33763328) (h:=35231744) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_3))
      (Bands.prune (j:=22) (k:=49) (s:=34406) (t:=35840) (u:=1024)
      (by decide) (l:=35231744) (h:=36700160) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=35840) (t:=37273) (u:=1024)
      (by decide) (l:=36700160) (h:=38167552) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_5))
      (Bands.prune (j:=22) (k:=49) (s:=37273) (t:=38707) (u:=1024)
      (by decide) (l:=38167552) (h:=39635968) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_6)))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=38707) (t:=40140) (u:=1024)
      (by decide) (l:=39635968) (h:=41103360) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_7))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=40140) (t:=41574) (u:=1024)
      (by decide) (l:=41103360) (h:=42571776) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_8))
      (Bands.prune (j:=22) (k:=49) (s:=41574) (t:=43008) (u:=1024)
      (by decide) (l:=42571776) (h:=44040192) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced12 band12_9))))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 29360128 44040192 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
