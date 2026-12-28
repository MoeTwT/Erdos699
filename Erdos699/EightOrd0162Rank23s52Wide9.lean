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

private theorem plus4Rate988x :
    Bands.exactRates (plus4.take 988) = true := by
  decide +kernel

private theorem minus4Rate878x :
    Bands.exactRates (minus4.take 878) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) 204516867 22238859780178 2255882 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 15360 16756 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 16756 18152 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 18152 19549 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 19549 20945 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 20945 22341 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 22341 23738 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 23738 25134 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 25134 26530 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 26530 27927 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_9 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 63 8192 27927 29323 204516867 22238859780178 36 2255882 = true := by
  decide +kernel

private theorem band9_10 :
    Fast6.band (Bands.reduced plus4 minus4 988 878)
      (Bands.reduced minus4 plus4 878 988) fees4
      ((minus4.take 878).map Term.w).sum 64 8192 29323 30720 204516867 22238859780178 37 2255882 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 125829120 251658240 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=15360) (t:=16756) (u:=8192)
      (by decide) (l:=125829120) (h:=137265152) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=988) (k:=878) (s:=16756) (t:=18152) (u:=8192)
      (by decide) (l:=137265152) (h:=148701184) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=18152) (t:=19549) (u:=8192)
      (by decide) (l:=148701184) (h:=160145408) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=19549) (t:=20945) (u:=8192)
      (by decide) (l:=160145408) (h:=171581440) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=988) (k:=878) (s:=20945) (t:=22341) (u:=8192)
      (by decide) (l:=171581440) (h:=183017472) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=22341) (t:=23738) (u:=8192)
      (by decide) (l:=183017472) (h:=194461696) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_5))
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=23738) (t:=25134) (u:=8192)
      (by decide) (l:=194461696) (h:=205897728) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.prune (j:=988) (k:=878) (s:=25134) (t:=26530) (u:=8192)
      (by decide) (l:=205897728) (h:=217333760) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_7))))
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=26530) (t:=27927) (u:=8192)
      (by decide) (l:=217333760) (h:=228777984) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_8))
      (Bands.join
      (Bands.prune (j:=988) (k:=878) (s:=27927) (t:=29323) (u:=8192)
      (by decide) (l:=228777984) (h:=240214016) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_9))
      (Bands.prune (j:=988) (k:=878) (s:=29323) (t:=30720) (u:=8192)
      (by decide) (l:=240214016) (h:=251658240) rfl rfl plus4Rate988x minus4Rate878x
      (Fast6.endpoints reduced9 band9_10))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 125829120 251658240 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
