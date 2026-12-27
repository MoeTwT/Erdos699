module

public import Erdos699.EightFourFloorWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Floor
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate52x :
    Bands.exactRates (plus4.take 52) = true := by
  decide +kernel

private theorem minus4Rate55x :
    Bands.exactRates (minus4.take 55) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 52 55)
      (Bands.reduced minus4 plus4 55 52) 1246737514 6586564445139 54718 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 52 55)
      (Bands.reduced minus4 plus4 55 52) fees4
      ((minus4.take 55).map Term.w).sum 49 640 2560 3840 1246737514 6586564445139 28 54718 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 52 55)
      (Bands.reduced minus4 plus4 55 52) fees4
      ((minus4.take 55).map Term.w).sum 50 640 3840 5120 1246737514 6586564445139 29 54718 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 1638400 3276800 :=
  (Bands.join
      (Bands.prune (j:=52) (k:=55) (s:=2560) (t:=3840) (u:=640)
      (by decide) (l:=1638400) (h:=2457600) rfl rfl plus4Rate52x minus4Rate55x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=52) (k:=55) (s:=3840) (t:=5120) (u:=640)
      (by decide) (l:=2457600) (h:=3276800) rfl rfl plus4Rate52x minus4Rate55x
      (Fast6.endpoints reduced8 band8_1)))

private theorem plus4Rate95x :
    Bands.exactRates (plus4.take 95) = true := by
  decide +kernel

private theorem minus4Rate79x :
    Bands.exactRates (minus4.take 79) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 95 79)
      (Bands.reduced minus4 plus4 79 95) 1060929247 6454038061322 54718 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 95 79)
      (Bands.reduced minus4 plus4 79 95) fees4
      ((minus4.take 79).map Term.w).sum 50 1024 3200 4800 1060929247 6454038061322 28 54718 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 95 79)
      (Bands.reduced minus4 plus4 79 95) fees4
      ((minus4.take 79).map Term.w).sum 51 1024 4800 6400 1060929247 6454038061322 29 54718 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 3276800 6553600 :=
  (Bands.join
      (Bands.prune (j:=95) (k:=79) (s:=3200) (t:=4800) (u:=1024)
      (by decide) (l:=3276800) (h:=4915200) rfl rfl plus4Rate95x minus4Rate79x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=95) (k:=79) (s:=4800) (t:=6400) (u:=1024)
      (by decide) (l:=4915200) (h:=6553600) rfl rfl plus4Rate95x minus4Rate79x
      (Fast6.endpoints reduced9 band9_1)))

private theorem plus4Rate248x :
    Bands.exactRates (plus4.take 248) = true := by
  decide +kernel

private theorem minus4Rate225x :
    Bands.exactRates (minus4.take 225) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 248 225)
      (Bands.reduced minus4 plus4 225 248) 646128401 5844007601287 54718 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 248 225)
      (Bands.reduced minus4 plus4 225 248) fees4
      ((minus4.take 225).map Term.w).sum 51 2560 2560 3840 646128401 5844007601287 28 54718 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 248 225)
      (Bands.reduced minus4 plus4 225 248) fees4
      ((minus4.take 225).map Term.w).sum 52 2560 3840 5120 646128401 5844007601287 29 54718 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 6553600 13107200 :=
  (Bands.join
      (Bands.prune (j:=248) (k:=225) (s:=2560) (t:=3840) (u:=2560)
      (by decide) (l:=6553600) (h:=9830400) rfl rfl plus4Rate248x minus4Rate225x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=248) (k:=225) (s:=3840) (t:=5120) (u:=2560)
      (by decide) (l:=9830400) (h:=13107200) rfl rfl plus4Rate248x minus4Rate225x
      (Fast6.endpoints reduced10 band10_1)))

private theorem plus4Rate733x :
    Bands.exactRates (plus4.take 733) = true := by
  decide +kernel

private theorem minus4Rate669x :
    Bands.exactRates (minus4.take 669) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 733 669)
      (Bands.reduced minus4 plus4 669 733) 232134281 3843069050220 54718 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 733 669)
      (Bands.reduced minus4 plus4 669 733) fees4
      ((minus4.take 669).map Term.w).sum 52 8192 1600 3200 232134281 3843069050220 28 54718 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 13107200 26214400 :=
  (Bands.prune (j:=733) (k:=669) (s:=1600) (t:=3200) (u:=8192)
      (by decide) (l:=13107200) (h:=26214400) rfl rfl plus4Rate733x minus4Rate669x
      (Fast6.endpoints reduced11 band11_0))

private theorem plus4Rate953x :
    Bands.exactRates (plus4.take 953) = true := by
  decide +kernel

private theorem minus4Rate942x :
    Bands.exactRates (minus4.take 942) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 953 942)
      (Bands.reduced minus4 plus4 942 953) 59184235 1893992215228 54718 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 953 942)
      (Bands.reduced minus4 plus4 942 953) fees4
      ((minus4.take 942).map Term.w).sum 53 20480 1280 2560 59184235 1893992215228 28 54718 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 26214400 52428800 :=
  (Bands.prune (j:=953) (k:=942) (s:=1280) (t:=2560) (u:=20480)
      (by decide) (l:=26214400) (h:=52428800) rfl rfl plus4Rate953x minus4Rate942x
      (Fast6.endpoints reduced12 band12_0))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 1638400 52428800 :=
  (Bands.join
      (Bands.join
      strip8
      strip9)
      (Bands.join
      strip10
      (Bands.join
      strip11
      strip12)))

end Erdos699.Peaks.Eight.FourPoint.Floor
