module

public import Erdos699.EightOrd0162Rank25s48Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate238x :
    Bands.exactRates (plus4.take 238) = true := by
  decide +kernel

private theorem minus4Rate378x :
    Bands.exactRates (minus4.take 378) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) 428646546 45947989297450 3600000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 62 4608 16384 17873 428646546 45947989297450 36 3600000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 17873 19362 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 19362 20852 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 20852 22341 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 22341 23831 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 23831 25320 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 25320 26810 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 63 4608 26810 28299 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 64 4608 28299 29789 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 64 4608 29789 31278 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 238 378)
      (Bands.reduced minus4 plus4 378 238) fees4
      ((minus4.take 378).map Term.w).sum 64 4608 31278 32768 428646546 45947989297450 37 3600000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 75497472 150994944 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=16384) (t:=17873) (u:=4608)
      (by decide) (l:=75497472) (h:=82358784) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=238) (k:=378) (s:=17873) (t:=19362) (u:=4608)
      (by decide) (l:=82358784) (h:=89220096) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=19362) (t:=20852) (u:=4608)
      (by decide) (l:=89220096) (h:=96086016) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=20852) (t:=22341) (u:=4608)
      (by decide) (l:=96086016) (h:=102947328) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=238) (k:=378) (s:=22341) (t:=23831) (u:=4608)
      (by decide) (l:=102947328) (h:=109813248) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=23831) (t:=25320) (u:=4608)
      (by decide) (l:=109813248) (h:=116674560) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=25320) (t:=26810) (u:=4608)
      (by decide) (l:=116674560) (h:=123540480) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.prune (j:=238) (k:=378) (s:=26810) (t:=28299) (u:=4608)
      (by decide) (l:=123540480) (h:=130401792) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_7))))
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=28299) (t:=29789) (u:=4608)
      (by decide) (l:=130401792) (h:=137267712) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.join
      (Bands.prune (j:=238) (k:=378) (s:=29789) (t:=31278) (u:=4608)
      (by decide) (l:=137267712) (h:=144129024) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_9))
      (Bands.prune (j:=238) (k:=378) (s:=31278) (t:=32768) (u:=4608)
      (by decide) (l:=144129024) (h:=150994944) rfl rfl plus4Rate238x minus4Rate378x
      (Fast6.endpoints reduced8 band8_10))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 75497472 150994944 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
