module

public import Erdos699.EightOrd0162Rank23s52Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate62x :
    Bands.exactRates (plus4.take 62) = true := by
  decide +kernel

private theorem minus4Rate62x :
    Bands.exactRates (minus4.take 62) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) 640389810 23388095839435 2255882 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 15360 16756 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 16756 18152 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 18152 19549 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 19549 20945 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 20945 22341 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 22341 23738 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 23738 25134 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 25134 26530 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 26530 27927 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_9 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 60 1024 27927 29323 640389810 23388095839435 36 2255882 = true := by
  decide +kernel

private theorem band6_10 :
    Fast6.band (Bands.reduced plus4 minus4 62 62)
      (Bands.reduced minus4 plus4 62 62) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 29323 30720 640389810 23388095839435 37 2255882 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 15728640 31457280 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=15360) (t:=16756) (u:=1024)
      (by decide) (l:=15728640) (h:=17158144) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=62) (k:=62) (s:=16756) (t:=18152) (u:=1024)
      (by decide) (l:=17158144) (h:=18587648) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=18152) (t:=19549) (u:=1024)
      (by decide) (l:=18587648) (h:=20018176) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=19549) (t:=20945) (u:=1024)
      (by decide) (l:=20018176) (h:=21447680) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=62) (k:=62) (s:=20945) (t:=22341) (u:=1024)
      (by decide) (l:=21447680) (h:=22877184) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=22341) (t:=23738) (u:=1024)
      (by decide) (l:=22877184) (h:=24307712) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=23738) (t:=25134) (u:=1024)
      (by decide) (l:=24307712) (h:=25737216) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.prune (j:=62) (k:=62) (s:=25134) (t:=26530) (u:=1024)
      (by decide) (l:=25737216) (h:=27166720) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_7))))
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=26530) (t:=27927) (u:=1024)
      (by decide) (l:=27166720) (h:=28597248) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_8))
      (Bands.join
      (Bands.prune (j:=62) (k:=62) (s:=27927) (t:=29323) (u:=1024)
      (by decide) (l:=28597248) (h:=30026752) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_9))
      (Bands.prune (j:=62) (k:=62) (s:=29323) (t:=30720) (u:=1024)
      (by decide) (l:=30026752) (h:=31457280) rfl rfl plus4Rate62x minus4Rate62x
      (Fast6.endpoints reduced6 band6_10))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 15728640 31457280 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
