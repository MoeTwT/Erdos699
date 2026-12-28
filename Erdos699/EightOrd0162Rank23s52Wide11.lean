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

private theorem plus4Rate1648x :
    Bands.exactRates (plus4.take 1648) = true := by
  decide +kernel

private theorem minus4Rate1482x :
    Bands.exactRates (minus4.take 1482) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) 83666192 20257393968634 2255882 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 15360 16756 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 16756 18152 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 18152 19549 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 19549 20945 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 20945 22341 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 22341 23738 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 23738 25134 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 25134 26530 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 26530 27927 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_9 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 65 32768 27927 29323 83666192 20257393968634 36 2255882 = true := by
  decide +kernel

private theorem band11_10 :
    Fast6.band (Bands.reduced plus4 minus4 1648 1482)
      (Bands.reduced minus4 plus4 1482 1648) fees4
      ((minus4.take 1482).map Term.w).sum 66 32768 29323 30720 83666192 20257393968634 37 2255882 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 503316480 1006632960 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=15360) (t:=16756) (u:=32768)
      (by decide) (l:=503316480) (h:=549060608) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1648) (k:=1482) (s:=16756) (t:=18152) (u:=32768)
      (by decide) (l:=549060608) (h:=594804736) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=18152) (t:=19549) (u:=32768)
      (by decide) (l:=594804736) (h:=640581632) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=19549) (t:=20945) (u:=32768)
      (by decide) (l:=640581632) (h:=686325760) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=1648) (k:=1482) (s:=20945) (t:=22341) (u:=32768)
      (by decide) (l:=686325760) (h:=732069888) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=22341) (t:=23738) (u:=32768)
      (by decide) (l:=732069888) (h:=777846784) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=23738) (t:=25134) (u:=32768)
      (by decide) (l:=777846784) (h:=823590912) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.prune (j:=1648) (k:=1482) (s:=25134) (t:=26530) (u:=32768)
      (by decide) (l:=823590912) (h:=869335040) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_7))))
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=26530) (t:=27927) (u:=32768)
      (by decide) (l:=869335040) (h:=915111936) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_8))
      (Bands.join
      (Bands.prune (j:=1648) (k:=1482) (s:=27927) (t:=29323) (u:=32768)
      (by decide) (l:=915111936) (h:=960856064) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_9))
      (Bands.prune (j:=1648) (k:=1482) (s:=29323) (t:=30720) (u:=32768)
      (by decide) (l:=960856064) (h:=1006632960) rfl rfl plus4Rate1648x minus4Rate1482x
      (Fast6.endpoints reduced11 band11_10))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 503316480 1006632960 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
